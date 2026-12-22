import Harness.Proofs.Transport.ReceiveRoutineRange
import Harness.Proofs.Transport.ReceiveRoutineStack
import Harness.Proofs.Transport.ReceiveRoutineMoves
import Harness.Proofs.Transport.ReceiveRoutineFlags
import Harness.Proofs.Transport.ReceiveRoutineConditions
import Harness.Proofs.Transport.ReceiveRoutineCalls

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
open _root_.Harness.Proofs.ProcessSlotTransport

theorem sites {r : KernelRun} {k t : Nat} (cut : Horizon r k t)
    (stack : StackStep) (move : RegMove.Transport) (alu : RegAluSteps)
    (logic : RegLogicSteps) (cmov : CondStep) (branch : JccRel8Step)
    (call : CallRelStep) (mul : MulR64Step) (ret : ExecutesSite r t 0x16fc) :
    ReceiveRoutineSites r t :=
  ⟨at1685 cut stack, at1686 cut, at1689 cut stack, at168b cut stack,
    at168c cut, at168f cut, at1692 cut call, at1697 cut, at169a cut, at16a1 cut,
    at16a8 cut alu, at16ab cut cmov, at16af cut move, at16b4 cut logic,
    at16b7 cut branch, at16b9 cut alu, at16bc cut branch, at16be cut alu,
    at16c5 cut move, at16cf cut, at16d2 cut mul, at16d5 cut logic,
    at16d9 cut, at16dc cut, at16df cut call, at16e4 cut, at16e7 cut alu,
    at16ea cut move, at16ef cut cmov, at16f2 cut logic, at16f5 cut cmov,
    at16f8 cut stack, at16f9 cut stack, at16fb cut stack, ret⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
