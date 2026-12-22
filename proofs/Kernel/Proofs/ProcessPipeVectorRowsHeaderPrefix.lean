import Kernel.Proofs.ProcessPipeVectorRowsHeader
import Kernel.Proofs.ProcessPipeVectorRowsDispatch

namespace Kernel.Proofs.Direct.ProcessPipeVector.Rows.Wide
open Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

open Lean Elab Command in
run_cmd do
  let dst := `Kernel.Proofs.Direct.ProcessPipeVector.Rows.Wide
  let parts := [``Pieces.notBuffer,``Pieces.scratch_away,``Pieces.offset_away,
    ``Pieces.stack_away,``Pieces.buf_away,``Pieces.copyTP,
    ``Pieces.readEntryTameP,``Pieces.readStepTameP,``Pieces.readFinishTameP,
    ``Pieces.readTameP,``Pieces.buffer_ringTameP,``Pieces.update_offsetP,
    ``Pieces.advance_tameP,``Pieces.advanceTameP,``Pieces.call_fileTameP,
    ``Pieces.file_copyTP,``Pieces.fetch_fileTP,``Pieces.buffer_fileTP,``Pieces.file_runTP]
  let dispatch := [``SysRead.Secure.Wide.closedPrefix,``SysRead.Secure.Wide.transferPicked,
    ``SysRead.Secure.Wide.positivePicked,``SysRead.Secure.Wide.runPicked,
    ``SysRead.Secure.Wide.nonFilePicked,``SysRead.Secure.Wide.selectedPicked,
    ``SysRead.Secure.Wide.inTablePicked,``SysRead.Secure.Wide.postPicked,
    ``SysRead.Secure.Wide.readPicked,``SysRead.Secure.Wide.lookup]
  let plans := (parts ++ dispatch).map fun n => (n,dst ++ `Prefix ++ n.getString!.toName)
  let changes := [(``ChildKeep.ParkKeep,``ChildKeep.Wide.ParkKeep),
    (``ChildKeep.ParkKeep.bounds,``ChildKeep.Wide.ParkKeep.bounds),
    (``ChildKeep.park_kstack,``ChildKeep.Wide.park_kstack),
    (``ChildKeep.ParkKeep.not_buf,``ChildKeep.Wide.ParkKeep.not_buf),
    (``ChildKeep.ParkKeep.not_offset,``ChildKeep.Wide.ParkKeep.not_offset),
    (``ChildKeep.ParkKeep.phys,``ChildKeep.Wide.ParkKeep.phys),
    (``ChildKeep.PhysKeep,``ChildKeep.Wide.PhysKeep),
    (``ChildKeep.PhysKeep.not_buffer,``ChildKeep.Wide.PhysKeep.not_buffer),
    (``Rows.PrefixTrack,``PrefixTrack),(``Rows.Lookup,``Lookup),
    (``Rows.PrefixPieces,``PrefixPieces),(``Rows.PrefixPieces.copy,``PrefixPieces.copy),
    (``Rows.PrefixPieces.ring,``PrefixPieces.ring),(``Rows.PrefixPieces.file,``PrefixPieces.file)] ++ plans
  let swap := fun (e : Expr) => e.replace fun t =>
    match t with
    | .const n us => (changes.find? fun p => p.1 == n).map fun p => .const p.2 us
    | _ => none
  for (src,name) in plans do
    let some (.thmInfo d) := (← getEnv).find? src | throwError "Missing read proof {src}"
    let type := swap d.type
    let value := swap d.value
    liftCoreM (addDecl (.thmDecl { name, type, value, levelParams := d.levelParams }))

theorem pieces : PrefixPieces := ⟨@Prefix.copyTP,@Prefix.buffer_ringTameP,@Prefix.file_runTP⟩

theorem lookup : Lookup := Prefix.lookup pieces

end Kernel.Proofs.Direct.ProcessPipeVector.Rows.Wide
