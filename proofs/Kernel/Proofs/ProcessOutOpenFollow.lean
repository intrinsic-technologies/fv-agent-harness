import Kernel.Proofs.ProcessOutOpenFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Registry.PC.Avoid (OtherCert OtherStep followOther)
open NetRun.DenialVisit (Widen Leaf LeafCert)
open SlotModel.FsRecovery.Close (ReleaseAll)
open SlotModel.FsRun.SysOpen (segOfLeaves release_input)
open RunGuardCold.Fresh (SegEnd)
open ProcessFiles (Update)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState}
  {k n : Nat} {x : View} {Q : View → Prop} {S : Resume.Post} {P : Addr → Prop}

theorem follow (handler : SlotModel.KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (mt : Matches x (view a))
    (cert : OtherCert P n x Q) (inp : ∀ q, P q → Inputs q)
    (sub : ∀ q, Widen ReleaseAll q → P q)
    (protect : ∀ {m r}, Frame P x.ram m → Frame P m r → Update m r) :
    Resume.PlanCost e sig Step n k a (fun l c =>
      SegEnd w e sig b k a l c ∧ (restricted w a.cpu.external → restricted w c.cpu.external) ∧
      ∃ y, Q y ∧ Matches y (view c)) := by
  have path := followOther (i := k) inp handler rd kc cert mt
  have full := SlotModel.SysTransition.costCarry (X := Step)
    (H := fun _ u => Frame P x.ram u.cpu.external) path (mt.mem.mono inp)
    (fun _ tick prior => ⟨protect prior tick.1.1.frame,prior.trans tick.1.1.frame⟩)
  refine (full.history.map (Q := Step) (fun _ _ _ _ _ hit => hit.2)).weaken ?_
  rintro l c ⟨route,_,⟨post,seg,keep,data,_,result⟩,_⟩
  have leaves : Span e sig (Leaf ReleaseAll w e sig) k a l c := by
    apply route.map
    rintro _ _ _ _ _ ⟨⟨⟨log,skip⟩,other⟩,_⟩
    exact ⟨⟨log.mono sub,skip⟩,other⟩
  refine ⟨segOfLeaves rd.world leaves rd post seg keep data,?_,result⟩
  intro hm
  exact leaves.fold (fun _ d => restricted w d.cpu.external) hm
    fun _ _ _ _ old _ hit => old.frame (hit.1.1.kernel.run.frame.mono fun _ hp => .inr (.inr hp))

omit [Kernel.Proofs.NetworkConfig] in
theorem input (q : Addr) (h : Widen Release q) : Inputs q := by
  rcases h with (old | mem) | other
  · exact release_input q (.inl old)
  · exact mem.input
  · exact other.input

omit [Kernel.Proofs.NetworkConfig] in
theorem subset (q : Addr) (h : Widen ReleaseAll q) : Widen Release q :=
  h.imp_left Or.inl

theorem relStepRP (handler : SlotModel.KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches x (view a))
    (cert : LeafCert Release n x Q)
    (next : ∀ l c y, SegEnd w e sig b k a l c → restricted w c.cpu.external → Q y →
      Matches y (view c) → ∃ m, Resume.PlanCost e sig Step m l c S) :
    ∃ m, Resume.PlanCost e sig Step m k a S := by
  have path := follow (k := k) (b := b) handler rd kc mt cert input subset
    (fun _ fr => Guard.update (fr.mono fun _ h => .inl (.inr h)))
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindVariable path (S := S) (by
    rintro l c ⟨seg,hc,y,q,rel⟩
    exact next l c y seg (hc hm) q rel)
  exact ⟨n+m,total⟩

theorem relStepP (handler : SlotModel.KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (mt : Matches x (view a))
    (cert : LeafCert Release n x Q)
    (next : ∀ l c y, SegEnd w e sig b k a l c → Q y → Matches y (view c) →
      ∃ m, Resume.PlanCost e sig Step m l c S) :
    ∃ m, Resume.PlanCost e sig Step m k a S := by
  have path := follow (k := k) (b := b) handler rd kc mt cert input subset
    (fun _ fr => Guard.update (fr.mono fun _ h => .inl (.inr h)))
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindVariable path (S := S) (by
    rintro l c ⟨seg,_,y,q,rel⟩
    exact next l c y seg q rel)
  exact ⟨n+m,total⟩

-- Match the parameters of SysOpen.OpenPhys during proof replay.
def check [Kernel.Proofs.NetworkConfig] (_ : InitialWorld) (_ : PlatformEnv) (_ : SignalSchedule) (_ : PlatformState) : Check :=
  Step

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit
