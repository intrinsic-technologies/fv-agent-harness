import Harness.Proofs.ProcessToolsMainOp
import Harness.Proofs.ProcessToolsFirstRequest
import Harness.Proofs.ProcessWorkspaceSpec

set_option autoImplicit false

namespace Harness.Proofs.ProcessWorkspace
open JobChannel.HTTPS.Agent JobChannel.Harness.Workspace

theorem Matches.snoc {r : KernelRun} {k stop : Nat} {xs : List Row} {qs : List Request}
    {x : Row} {q : Request} (h : Matches r k stop True xs qs)
    (row : Receipt r k stop x q) : Matches r k stop True (xs ++ [x]) (qs ++ [q]) := by
  induction h with
  | nil done =>
    rw [done trivial]
    exact .cons row (.nil fun _ => rfl)
  | cons prev _ ih => exact .cons prev ih

end Harness.Proofs.ProcessWorkspace

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open ToolsEffects
open _root_.JobChannel.Harness.Workspace (Request)

inductive ManifestTrace : List Request → Nat → BitVec 32 → FileOp → Prop where
  | mkdir : ManifestTrace [.setup 0 mkdirAttempt] 0 1 .opening
  | more {qs i v op e code next} :
      ManifestTrace qs i v op → manifest[i]? = some e →
      op.valid e code → op.inRange e → op.after e code = .inr next →
      ManifestTrace (qs ++ [.setup i (op.attempt e code)]) i v next
  | done {qs i v op e code ok} :
      ManifestTrace qs i v op → manifest[i]? = some e →
      op.valid e code → op.inRange e → op.after e code = .inl ok →
      ManifestTrace (qs ++ [.setup i (op.attempt e code)]) (i+1) (if ok then v else 0) .opening

end JobChannel.HTTPS.Agent.ProcessTools.Main
