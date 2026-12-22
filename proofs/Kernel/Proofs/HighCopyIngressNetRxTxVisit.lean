import Kernel.Proofs.HighCopyIngressNetRxTxRoute
import Kernel.Proofs.HighCopyRouteTxPlan
import Kernel.Proofs.HighCopyIngressNetRxRouteScheduled
import Kernel.Proofs.HighCopyStackTxPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena Kernel.Spec.Elf
open Direct.HighCert (Backing Policy Protects)
open Direct.RunService (Active)
open Kernel.Proofs.Direct.SlotModel.NetRun.Send (Fits)
open Kernel.Proofs.Direct.SlotModel.DwordCompare (NetCall)
open Kernel.Proofs.Direct.ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {k h n : Nat} {b base : PlatformState} {live : List RxCompletion} {x : View}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop} {Q : View → Prop} {I : Resume.Post}

def NoRxBooked (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun i a c o => NoRxVisit D J w e sig i a c o ∧ Registry.PC.skip a ∧ c.cpu.MXCSR = a.cpu.MXCSR

theorem skipBooked (path : RxRoute.HighCert.Checked w D J False n x Q)
    (handler : KernelHandler w e sig) (ready : SlotModel.HighCert.Ready w e b)
    (state : KernelState b) (same : Direct.HighCert.Matches D x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (safe : Protects w J) (policy : Policy e sig (SlotModel.HighCert.Trace D J w e sig) D I)
    (inv : I k b) :
    Resume.PlanCost e sig (NoRxBooked D J w e sig) n k b
      (fun i c => I i c ∧ Backing b.cpu.external c.cpu.external ∧
        SlotModel.HighCert.KernelResult D w e b Q c) := by
  have marked := path.follow (A := fun _ => False) (i := k) handler ready state
    (.refl b) (.refl b) False.elim same fr safe
    (SlotModel.HighCert.policyBacking b.cpu.external policy) ⟨inv,fun _ hp => hp⟩
    (fun _ h => h.elim)
  refine (marked.map (Q := NoRxBooked D J w e sig) ?_).weaken fun out => ⟨out.1.1,out.1.2,out.2⟩
  intro i a c o _ step
  refine ⟨⟨step.1.1,step.1.2.1,?_⟩,step.2⟩
  intro eq
  obtain ⟨_,_,_,_,_,_,bad,_,_⟩ := step.1.2.2 eq
  exact bad

theorem txVisitBooked (handler : KernelHandler w e sig) (ready : SlotModel.HighCert.Ready w e b)
    (state : KernelState b) (active : Active e sig base h live k b) (svc : Tx.inServiceKernel pin b)
    (ip : x.pc = 0x2094b0) (call : NetCall x) (up : memLoad x.ram 0x62a9d8 32 ≠ 0)
    (fit : Fits x.regs[2]) (layout : Direct.UserMap.LayoutWords x.ram)
    (tree : UserState.Tree x.ram 0) (back : UserRun.SlotBacked x.ram 0)
    (dma : FlowCert.DmaBacked x.ram)
    (same : Direct.HighCert.Matches (SendWindow x) x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external) :
    ∃ n, Resume.PlanCost e sig (NoRxBooked (SendWindow x) (SendLog x x) w e sig)
      (17 + (n + branchCost x)) k b (TxPost w e sig base h live b x) := by
  obtain ⟨n,path⟩ := RxRoute.HighCert.txGuard ready.world ip call up fit layout tree back dma
  have lo : enaTxBufBase ≤ (0x1620000#64).toNat := by decide
  have hi := sendBound fit
  refine ⟨n,?_⟩
  apply (skipBooked path handler ready state same fr
    (Protects.tx ready.world lo hi) (Active.tx_policy lo hi) active).weaken
  rintro u c ⟨now,present,rdy,kernel,kept,data,t,out,rel,stable⟩
  have service : Tx.inServiceKernel pin c := ⟨rdy.core.priv,by rw [kept.root]; exact svc.2⟩
  exact ⟨now,present,rdy,kernel,kept,data,t,out.stop fit rel service,rel,stable⟩

end Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
