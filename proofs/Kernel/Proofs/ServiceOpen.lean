import Lean.Elab.Command
import Kernel.Proofs.CheckedEna

namespace Kernel.Proofs.Direct.Service

scoped elab "openPhysicalEnaInternals" : command => do
  Lean.Elab.Command.modifyScope fun s => { s with openDecls := .simple physicalEnaNs [] :: s.openDecls }

scoped elab "openEnaInternals" : command => do
  let ns := Lean.Name.append (.num `_private.Kernel.Proofs.CheckedEna 0) `Kernel.Proofs.Checked.Ena
  Lean.Elab.Command.modifyScope fun s => { s with openDecls := .simple ns [] :: sharedEnaDecls ++ s.openDecls }

scoped elab "openEnaReplay" : command => do
  Lean.Elab.Command.modifyScope fun s =>
    { s with openDecls := .explicit `Physical physicalEnaNs :: s.openDecls }

end Kernel.Proofs.Direct.Service
