import Kernel.Proofs.ProcessFilesTrap
import Kernel.Proofs.UserCopyCallerVector

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File.Sites
open Lean Elab Command
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

run_cmd do
  let dst := `Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File.Sites
  let sub : Kernel.Proofs.CopyReplay.Substitution := ⟨dst,[
    (``StackCopy.SCertU,``StackCopy.Files.SCertU),
    (``StackCopy.SCertU.rec,``StackCopy.Files.SCertU.rec),
    (``StackCopy.SCertU.bind,``StackCopy.Files.SCertU.bind),
    (``StackCopy.SCertU.issue,``StackCopy.Files.SCertU.issue),
    (``StackCopy.SCertU.done,``StackCopy.Files.SCertU.done),
    (``StackCopy.markStack,``StackCopy.Files.markStack),
    (``StackCopy.awayEntries,``StackCopy.Files.awayEntries)].foldl
      (fun rules pair => rules.insert pair.1 pair.2) ({} : NameMap Name)⟩
  let names := #[``toCopyK,``callWriteK,``failedK,``shortK,``lastK,``moreK,``loopK,``invalidK,
    ``StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.finish,
    ``StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.copyCheck,
    ``StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.countCheck,
    ``StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.noVectors]
  let targets := names.map fun n => `Kernel.Proofs.Direct.SlotModel.StackCopyU.Local ++
    `Kernel.Proofs.Direct.SlotModel.StackCopyX.Local ++ n
  liftCoreM <| Kernel.Proofs.CopyReplay.run sub targets
  for n in targets do
    let some (.thmInfo info) := (← getEnv).find? (dst ++ n)
      | throwError "Missing dispatcher check for {n}"
    let name := dst ++ n.getString!.toName
    let type := info.type
    let value := mkConst info.name
    liftCoreM (addDecl (.thmDecl { name, type, value, levelParams := info.levelParams }))

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File.Sites
