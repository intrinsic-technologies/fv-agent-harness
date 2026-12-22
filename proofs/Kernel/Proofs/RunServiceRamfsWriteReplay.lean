import Kernel.Proofs.NicAdminMacTrackRxCheck
import Kernel.Proofs.RunServiceRamfsWrite
import Kernel.Proofs.HighCopySilentAdminPath
import Kernel.Proofs.HighCopyStackLeaf
import Kernel.Proofs.HighCopyStackVa
import Kernel.Proofs.NanoTimeHandled
import Kernel.Proofs.NicBarLinkFinish
import Kernel.Proofs.PrepCertScanSetup
import Kernel.Proofs.PrepMapStatus
import Kernel.Proofs.PrepMemorySeed
import Kernel.Proofs.PrepParamsExit
import Kernel.Proofs.PrepPciDispatch
import Kernel.Proofs.PrepPciStatus
import Kernel.Proofs.PrepRamCallSteps
import Kernel.Proofs.ProcessRunSuccess
import Kernel.Proofs.RandomRunSlotCopy
import Kernel.Proofs.UserFaultSwitchAt
import Kernel.Proofs.UserImageRunSlotLeaves

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open Lean Elab Command
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

private def expandedName (n : Name) : Name :=
  n.replacePrefix `Kernel.Proofs.Direct.SlotModel.RamfsWrite
    `Kernel.Proofs.Direct.SlotModel.RamfsWrite.Expanded

private partial def exposeTrack (env : Environment) (e : Expr) : Expr :=
  e.replace fun t =>
    match t.getAppFn with
    | .const n us =>
      if !(`Kernel.Proofs.Direct.SlotModel.RamfsWrite).isPrefixOf n then none
      else if n == ``Track then
        match env.find? n with
        | some (.defnInfo d) => some ((d.value.instantiateLevelParams d.levelParams us).beta t.getAppArgs)
        | _ => none
      else if env.contains (expandedName n) then
        if t.isConst then some (mkConst (expandedName n) us) else none
      else
        match env.find? n with
        | some (.thmInfo d) =>
          if !d.type.getUsedConstants.contains ``Track then none
          else if n == ``metaStore64 then
            some (exposeTrack env ((d.value.instantiateLevelParams d.levelParams us).beta t.getAppArgs))
          else if t.isConst then
            some (exposeTrack env (d.value.instantiateLevelParams d.levelParams us))
          else none
        | _ => none
    | _ => none

elab "ramfs_expand " id:ident : command => do
  let env ← getEnv
  let n := `Kernel.Proofs.Direct.SlotModel.RamfsWrite ++ id.getId
  let some (.thmInfo d) := env.find? n | throwError "Expected a RAMFS theorem at {n}"
  let type := exposeTrack env d.type
  let value := exposeTrack env d.value
  liftCoreM <| addDecl (.thmDecl { name := expandedName n, type, value, levelParams := d.levelParams })

ramfs_expand allocate
ramfs_expand finish
ramfs_expand gapTrack
ramfs_expand fileTracks

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
