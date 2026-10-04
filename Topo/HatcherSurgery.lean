import Topo.HatcherSurgeryFiniteCut
import Topo.HatcherSurgeryConcreteStep
import Topo.HatcherSurgeryConcreteCut
import Topo.HatcherSurgeryConcreteHatcherStep

/-! HatcherSurgery: essential first cuts, adaptive boundary pushes, loop replacements,
local crossing pieces, and a concrete first-crossing Hatcher certificate.
This foundational module does not assemble general surgery descent.
The final assembly is in CurveComplexClassicalAssembly and CurveComplexClassical,
where the proved surgery specifications yield hatcher_contractible. -/
