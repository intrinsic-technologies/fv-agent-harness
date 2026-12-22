import Kernel.Proofs.UserCopyNetSite
import Kernel.Proofs.UserCopyNetTxRoute
import Kernel.Proofs.UserCopySites
import Kernel.Proofs.HighCopyIngressNetRxTxVisit
import Kernel.Proofs.UserCopyNetRouteScheduled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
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

theorem skipBookedCopy (path : CopyRoute.HighCert.Checked w D J False n x Q)
    (handler : KernelHandler w e sig) (ready : SlotModel.HighCert.Ready w e b)
    (state : KernelState b) (same : Direct.HighCert.Matches D x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (safe : Protects w J) (policy : Policy e sig (SlotModel.HighCert.Trace D J w e sig) D I)
    (inv : I k b) :
    Resume.PlanCost e sig (CopyGuard.WithSite e sig 0 (NoRxBooked D J w e sig)) n k b
      (fun i c => I i c ∧ Backing b.cpu.external c.cpu.external ∧
        SlotModel.HighCert.KernelResult D w e b Q c) := by
  have marked := path.follow (A := fun _ => False) (i := k) handler ready state
    (.refl b) (.refl b) False.elim same fr safe
    (SlotModel.HighCert.policyBacking b.cpu.external policy) ⟨inv,fun _ hp => hp⟩
    (fun _ h => h.elim)
  refine (marked.map (Q := CopyGuard.WithSite e sig 0 (NoRxBooked D J w e sig)) ?_).weaken fun out => ⟨out.1.1,out.1.2,out.2⟩
  intro i a c o _ step
  have clear : CopyRoute.entry a.cpu.RIP ≠ true := by
    intro hit
    obtain ⟨_,_,_,_,_,_,bad,_,_⟩ := step.2.2.1 hit
    exact bad
  have skip := CopyRoute.noEntry clear
  exact ⟨⟨⟨step.1,step.2.1,skip.2.1⟩,step.2.2.2⟩,skip.1,.other skip.2⟩

abbrev TxMarkedCopy (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (base : PlatformState) (h : Nat) (live : List RxCompletion) (b : PlatformState) (x : View) :=
  CopyRoute.HighCert.Marked (SendWindow x) (SendLog x x) w e sig b
    (fun i a => Active e sig base h live i a ∧ Backing b.cpu.external a.cpu.external)
    (SlotModel.NetRun.Send.ToCopy x)

theorem txMarkedSite (handler : KernelHandler w e sig)
    (fit : Fits x.regs[2]) (tree : UserState.Tree x.ram 0)
    (back : UserRun.SlotBacked x.ram 0) (dma : FlowCert.DmaBacked x.ram)
    {a c : PlatformState} {o : StepObs} (mark : TxMarkedCopy w e sig base h live b x k a c o) :
    CopyGuard.WithSite e sig 0 (NoRxBooked (SendWindow x) (SendLog x x) w e sig) k a c o := by
  by_cases hit : CopyRoute.entry a.cpu.RIP = true
  · obtain ⟨⟨now,_⟩,ready,state,_,_,y,start,same,fr⟩ := mark.2.2.1 hit
    obtain ⟨off,skip,site⟩ := txSite handler ready state now start fit tree back dma same fr
    exact ⟨⟨⟨mark.1,mark.2.1,skip⟩,mark.2.2.2⟩,off,site⟩
  · have skip := CopyRoute.noEntry hit
    exact ⟨⟨⟨mark.1,mark.2.1,skip.2.1⟩,mark.2.2.2⟩,skip.1,.other skip.2⟩

theorem txVisitBookedCopy
    (handler : KernelHandler w e sig) (ready : SlotModel.HighCert.Ready w e b)
    (state : KernelState b) (active : Active e sig base h live k b) (svc : Tx.inServiceKernel pin b)
    (ip : x.pc = 0x2094b0) (call : NetCall x) (up : memLoad x.ram 0x62a9d8 32 ≠ 0)
    (fit : Fits x.regs[2]) (layout : Direct.UserMap.LayoutWords x.ram)
    (tree : UserState.Tree x.ram 0) (back : UserRun.SlotBacked x.ram 0)
    (dma : FlowCert.DmaBacked x.ram)
    (same : Direct.HighCert.Matches (SendWindow x) x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external) :
    ∃ n, Resume.PlanCost e sig
      (CopyGuard.WithSite e sig 0 (NoRxBooked (SendWindow x) (SendLog x x) w e sig))
      (17 + (n + branchCost x)) k b (TxPost w e sig base h live b x) := by
  obtain ⟨n,copy⟩ := CopyRoute.HighCert.txCopy ready.world fit tree back dma
  have lo : enaTxBufBase ≤ (0x1620000#64).toNat := by decide
  have hi := sendBound fit
  have safe : Protects w (SendLog x x) := .tx ready.world lo hi
  have policy : Policy e sig (SlotModel.HighCert.Trace (SendWindow x) (SendLog x x) w e sig)
      (SendWindow x) (fun i a => Active e sig base h live i a ∧ Backing b.cpu.external a.cpu.external) :=
    SlotModel.HighCert.policyBacking b.cpu.external (Active.tx_policy lo hi)
  have skip : ∀ v, SlotModel.NetRun.Send.ToCopy x v → v.pc ≠ KernelLinkMap.pinned.execCloexecPc := by
    intro v start
    have pc : v.pc = 0x205970 := start.request.pc
    rw [pc]
    decide
  have before : CopyRoute.HighCert.Checked w (SendWindow x) (SendLog x x)
      False 17 x (StackOnly.NetRun.Send.ToCopy x) :=
    .ofDirect (CopyRoute.NetRun.Send.enterCopy ip call up fit layout)
  have path : Resume.PlanCost e sig (TxMarkedCopy w e sig base h live b x)
      (17 + (n + branchCost x)) k b (TxPost w e sig base h live b x) := by
    refine (before.follow (A := SlotModel.NetRun.Send.ToCopy x) (i := k)
      handler ready state (.refl b) (.refl b) False.elim same fr safe policy
      ⟨active,fun _ hp => hp⟩ skip).bind ?_
    rintro u a ⟨inv,rdy,kernel,kept,data,y,start,matchY,stable⟩
    have tail := (copy start.slot).bind (k := branchCost x) fun _ post =>
      .ofDirect (CopyRoute.HighCert.txBranch start.slot post tree back)
    apply (tail.follow (A := SlotModel.NetRun.Send.ToCopy x) (i := u)
      handler rdy kernel kept data (fun _ => start.slot) matchY stable safe policy inv skip).weaken
    rintro v c ⟨⟨now,present⟩,last,sc,keep,dat,t,out,rel,frame⟩
    have service : Tx.inServiceKernel pin c := ⟨last.core.priv,by rw [keep.root]; exact svc.2⟩
    exact ⟨now,present,last,sc,keep,dat,t,out.stop fit rel service,rel,frame⟩
  exact ⟨n,path.map fun _ _ _ _ _ step => txMarkedSite handler fit tree back dma step⟩

end Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
