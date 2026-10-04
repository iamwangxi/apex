"""Conservative Lean source checks, retaining executable string interpolants."""
import re

FORBIDDEN = re.compile(r'\b(sorry|admit|sorryAx|axiom|opaque|unsafe|native_decide|implemented_by|extern)\b')

def lean_code(text, preserve_literal_terms=True):
    """Mask comments/literal text, retaining nested {Lean terms} and line numbers.

    Every brace expression in every string literal is conservatively checked
    for forbidden items, regardless of prefix, line breaks or macro context.
    Escaped braces, strings inside terms, nested comments and character
    literals are distinguished from term delimiters. The environment audit
    additionally checks elaborated declarations independently of this lexer.
    """
    out = list(text)
    n = len(text)
    def mask(a,b):
        for k in range(a,b):
            if text[k] != '\n':out[k]=' '
    def keep_balanced_fragments(lo,hi,raw=False):
        stack=[];j=lo
        while j<hi:
            if not raw and text[j]=='\\':j+=2;continue
            if text[j]=='{':stack.append(j)
            elif text[j]=='}' and stack:
                start=stack.pop()+1
                fragment=text[start:j]
                try:preserved=lean_code(fragment)
                except ValueError:
                    preserved=re.sub(r'"(?:\\.|[^"\\])*"',lambda m:
                        ''.join('\n' if c=='\n' else ' ' for c in m[0]),fragment)
                out[start:j]=list(preserved)
            j+=1
    def parse_string(i):
        start=i;mask(i,i+1);i+=1
        while i<n:
            if text[i]=='\\':
                mask(i,min(i+2,n));i+=2
            elif text[i]=='"':
                mask(i,i+1);return i+1
            elif text[i]=='{':
                i=code(i+1,True)
            else:
                mask(i,i+1);i+=1
        raise ValueError('unterminated Lean string at line '+str(text.count('\n',0,start)+1))
    def string(i):
        saved=out.copy()
        try:
            return parse_string(i)
        except ValueError:
            # A normal literal may contain unmatched textual braces. Do not
            # impose term grammar on data or erase code following that literal.
            out[:]=saved
            j=i+1
            while j<n:
                if text[j]=='\\':j+=2
                elif text[j]=='"':
                    mask(i,j+1);keep_balanced_fragments(i+1,j);return j+1
                else:j+=1
            raise ValueError('unterminated Lean string')
    def code(i, close_brace=False):
        braces=0
        while i<n:
            if text.startswith('--',i):
                end=text.find('\n',i);end=n if end<0 else end
                mask(i,end);i=end
            elif text.startswith('/-',i):
                start=i;depth=1;i+=2
                while i<n and depth:
                    if text.startswith('/-',i):depth+=1;i+=2
                    elif text.startswith('-/',i):depth-=1;i+=2
                    else:i+=1
                if depth:raise ValueError('unterminated Lean comment')
                mask(start,i)
            elif text[i]=='«':
                end=text.find('»',i+1)
                if end<0:raise ValueError('unterminated quoted identifier')
                # Preserve its content for normalized identifier comparisons.
                i=end+1
            elif text[i]=='r' and (i==0 or not (text[i-1].isalnum() or text[i-1]=='_')) and re.match(r'r#+"|r"',text[i:]):
                head=re.match(r'r(#+)?"',text[i:]);hashes=head[1] or ''
                end=text.find('"'+hashes,i+len(head[0]))
                if end<0:raise ValueError('unterminated Lean raw string')
                body_start=i+len(head[0]);body_end=end;end+=1+len(hashes)
                saved=out.copy();mask(i,body_start);j=body_start
                try:
                    while j<body_end:
                        if text[j]=='{':
                            j=code(j+1,True)
                            if j>body_end:raise ValueError('textual raw-string brace')
                        else:mask(j,j+1);j+=1
                    mask(body_end,end)
                except ValueError:
                    out[:]=saved;mask(i,end)
                    # Preserve balanced fragments even when surrounding raw
                    # data has unmatched braces; inspect forbidden items only.
                    keep_balanced_fragments(body_start,body_end,raw=True)
                if not preserve_literal_terms:mask(i,end)
                i=end

            elif text[i]=='"':
                start=i;i=string(i)
                if not preserve_literal_terms:mask(start,i)
            elif text[i]=="'" and re.match(r"'(?:\\.|[^'\\\n])'",text[i:]):
                char=re.match(r"'(?:\\.|[^'\\\n])'",text[i:])
                end=i+len(char[0]);mask(i,end);i=end
            elif close_brace and text[i]=='}':
                if braces==0:return i+1
                braces-=1;i+=1
            else:
                if close_brace and text[i]=='{':braces+=1
                i+=1
        if close_brace:raise ValueError('unterminated Lean string interpolant')
        return i
    code(0)
    return ''.join(out)

def normalize_identifiers(code):
    return code.replace('«','').replace('»','')

def check_source(text, name='<source>'):
    code=normalize_identifiers(lean_code(text))
    hit=FORBIDDEN.search(code)
    if hit:
        line=code.count('\n',0,hit.start())+1
        raise RuntimeError(f'forbidden Lean token {hit.group()}: {name}:{line}')
    for option in re.finditer(r'\bset_option\s+([\w]+(?:\s*\.\s*[\w]+)*)',code):
        key=re.sub(r'\s+','',option[1]).removeprefix('_root_.')
        lower=key.lower()
        if key=='debug' or key.startswith('debug.') or 'kernel' in lower or lower=='trustlevel':
            raise RuntimeError(f'kernel-check override: {key}: {name}')
    return code
