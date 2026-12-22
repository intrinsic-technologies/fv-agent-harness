import Lean.Elab.Command
import Kernel.Spec.Ena

namespace Kernel.Proofs.Direct.Service

def physicalEnaNs : Lean.Name :=
  Lean.Name.append (.num `_private.Kernel.Spec.Ena 0) `Kernel.Spec.Ena

def sharedEnaDecls : List Lean.OpenDecl :=
  .explicit `ringShape (physicalEnaNs ++ `ringValid) ::
  [`readBytes, `field, `regWord, `status, `readlessReadable, `phase, `ringEntry,
   `advance, `queue, `usedCqIds, `nextFreeCqId, `consume, `capture, `RxPost].map
    (fun n => .explicit n (physicalEnaNs ++ n))

scoped elab "openSharedEnaInternals" : command => do
  Lean.Elab.Command.modifyScope fun s => { s with openDecls := sharedEnaDecls ++ s.openDecls }

end Kernel.Proofs.Direct.Service
