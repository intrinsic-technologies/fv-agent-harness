import Kernel.Proofs.ProcessPipeVectorRowsLookup
import Kernel.Proofs.ChildKeepCopy

namespace Kernel.Proofs.Direct.ProcessPipeVector.Rows.Pieces
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

theorem notBuffer {p : Addr} (lo : 0x629980 ≤ p.toNat) (hi : p.toNat < 0x62a980) :
    ¬ ChildKeep.ParkKeep p :=
  fun hp => ChildKeep.PhysKeep.not_buffer lo hi hp.phys

open Lean Elab Command in
run_cmd do
  let dst := `Kernel.Proofs.Direct.ProcessPipeVector.Rows.Pieces
  let plans := [``PrepCopy.Pipe.scratch_away,``SysTransition.offset_away,
    ``SysRead.stack_away,``SysRead.Secure.buf_away,``SysRead.Secure.copyTP,
    ``PrepCopy.Pipe.readEntryTameP,``PrepCopy.Pipe.readStepTameP,``PrepCopy.Pipe.readFinishTameP,
    ``PrepCopy.Pipe.readTameP,``SysRead.buffer_ringTameP,
    ``SysTransition.update_offsetP,``SysTransition.advance_tameP,``SysRead.Buffered.advanceTameP,
    ``SysRead.call_fileTameP,``SysRead.Secure.file_copyTP,``SysRead.Secure.fetch_fileTP,
    ``SysRead.Secure.buffer_fileTP,``SysRead.Secure.file_runTP].map
    fun n => (n,dst ++ n.getString!.toName)
  let replacements := [(``SysTransition.ParkKeep,``ChildKeep.ParkKeep),
    (``SysTransition.ParkKeep.bounds,``ChildKeep.ParkKeep.bounds),
    (``SysTransition.park_kstack,``ChildKeep.park_kstack),(``SysRead.Secure.TameP,``PrefixTrack),
    (``SysTransition.ParkKeep.not_buf,``ChildKeep.ParkKeep.not_buf),
    (``SysTransition.ParkKeep.not_buffer,``notBuffer),
    (``SysTransition.ParkKeep.not_offset,``ChildKeep.ParkKeep.not_offset)] ++ plans
  let swap := fun (e : Expr) => e.replace fun t =>
    match t with
    | .const n us => (replacements.find? fun p => p.1 == n).map fun p => .const p.2 us
    | _ => none
  for (src,name) in plans do
    let some (.thmInfo d) := (← getEnv).find? src | throwError "Missing read prefix {src}"
    let type := swap d.type
    let value := swap d.value
    liftCoreM (addDecl (.thmDecl { name, type, value, levelParams := d.levelParams }))

theorem pieces : PrefixPieces := ⟨@copyTP,@buffer_ringTameP,@file_runTP⟩

end Kernel.Proofs.Direct.ProcessPipeVector.Rows.Pieces
