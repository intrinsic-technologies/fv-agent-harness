import Kernel.Proofs.ProcessForkBody
import Kernel.Proofs.ProcessForkSource

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.NetRun (pidCounter)
open Direct.UserImage (acceptable journal)
open Kernel.Proofs.Direct.SlotModel.HighCert (FTrackKF ForkTrackF KernelResult)
open ProcessFiles (ForkPrior ForkCopyFrom ForkCopyAt)
open ProcessFiles.Ordinary (Cost)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 900000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {p c : Fin 16}
  {j h k n m initial : Nat} {b x f : PlatformState} {ip : Addr} {rs : Regs}

abbrev BeforeInterval (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p c : Fin 16) (initial n k : Nat) (b : PlatformState) (Q : View → Prop) :=
  Cost e sig (FinishLog w e sig p c initial) n k b
    (fun _ d => KernelResult (fun _ => False) w e b Q d)

theorem beforeBind {Q R : View → Prop}
    (first : BeforeInterval w e sig p c initial n k b Q)
    (next : ∀ {i d y}, Q y → ForkPoint w e y d → BeforeInterval w e sig p c initial m i d R) :
    BeforeInterval w e sig p c initial (n+m) k b R := by
  apply Cost.bind first
  rintro i d ⟨ready,state,kept,data,y,post,same,stable⟩
  apply Cost.weaken (next (i := i) post ⟨ready,state,same,stable⟩)
  rintro j z ⟨rd,st,kd,dd,last⟩
  exact ⟨rd,st,kept.trans kd,data.trans dd,last⟩

theorem beforeSuccess (handler : KernelHandler w e sig) (start : ForkPoint w e (view b) b)
    (a : CopySource rs p c (view b)) (dz : c ≠ 0)
    (ok : acceptable (copyRam b.cpu.external) p c) :
    ∃ n, 3 ≤ n ∧ BeforeInterval w e sig p c (pidCounter b) n k b
      (StageReply rs p c (view b)) := by
  obtain ⟨n,big,head⟩ := Kernel.Proofs.ForkBody.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.toIncrementStages
    (D := fun _ => False) start.ready.world a dz ok
  refine ⟨n+(1+(childCost (copyRam b.cpu.external) p+(1+7))),by omega,?_⟩
  apply beforeBind (Kernel.Proofs.ForkBody.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ordinaryInterval
    handler start head)
  intro i u x inc point
  apply beforeBind (Kernel.Proofs.ForkBody.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.incrementInterval
    handler point inc)
  rintro j v y ⟨eq,setup⟩ next
  apply beforeBind (Kernel.Proofs.ForkBody.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.setupInterval
    handler next inc eq setup)
  rintro t z viewZ ⟨pub,count⟩ atStore
  have reply : ∀ t, StageReply rs p c (view b) t → ForkReply rs p c (view b) t :=
    fun _ h => h.reply ok
  have parent := Kernel.Proofs.ForkBody.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.publicationParent
    (Kernel.Proofs.ForkBody.Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.weaken pub reply) ok
  apply beforeBind (Kernel.Proofs.ForkBody.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.publicationInterval
    handler atStore pub count parent)
  rintro r s post rfl after
  exact Kernel.Proofs.ForkBody.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ordinaryInterval
    handler after (FTrackKF.ofAvoid pub.afterStore)

omit [Kernel.Proofs.NetworkConfig] in
theorem beforeFailure (hw : valid w) (a : CopySource rs p c (view b)) (dz : c ≠ 0)
    (bad : ¬ acceptable (copyRam b.cpu.external) p c) :
    ∃ n, 3 ≤ n ∧ FTrackKF w (p ≠ 0) (fun _ => False) (journal c) n (view b)
      (ForkReply rs p c (view b)) := by
  obtain ⟨n,big,copy⟩ := Kernel.Proofs.ForkBody.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.forkTame
    (D := fun _ => False) hw a dz
  refine ⟨n+8,by omega,copy.bind ?_⟩
  rintro v ⟨y,⟨arg,eq⟩,post⟩
  refine (FTrackKF.ofAvoid
    (Kernel.Proofs.ForkBody.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.ProcessRun.ForkImageInput.rejected
      arg post (by rw [eq]; exact bad))).weaken fun z out => ⟨y,eq,out⟩

def CopiedAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (p : Fin 16) (ip : Addr) (l : Nat) (f : PlatformState) : Resume.Post := fun t d =>
  ∃ h x c, ForkCopyFrom w e sig b j p ip h x c l f ∧
    l < t ∧ restricted w d.cpu.external ∧ Kept f d ∧ DataKept f d ∧
    ∃ z, ForkPoint w e z d ∧
      ((Direct.UserImage.acceptable (copyRam f.cpu.external) p c ∧
        Span e sig (SuccessTameTick w e sig b p c (NetRun.pidCounter f)) l f t d ∧
        StageReply (view x).regs p c (view f) z) ∨
      (¬ Direct.UserImage.acceptable (copyRam f.cpu.external) p c ∧
        Span e sig (CopyTameTick w e sig b p c) l f t d ∧
        ForkReply (view x).regs p c (view f) z))

theorem beforeReply (he : EnvValid c6iMetalLayout e)
    (src : ForkCopyFrom w e sig b j p ip h x c k f) :
    Resume.PrefixPlan e sig ForkPrior k f (CopiedAt w e sig b j p ip k f) := by
  have sel := src.selected
  have ready := HighCert.Ready.ofImage sel.ready sel.image src.dma
  have dz : c ≠ 0 := by have := src.big; omega
  by_cases ok : acceptable (copyRam f.cpu.external) p c
  · have start : ForkPoint w e (view f) f := ⟨ready,sel.kernel,.refl _,.refl _⟩
    obtain ⟨n,big,plan⟩ := beforeSuccess (k := k) (sig := sig) (kernelHandler he) start src.copy dz ok
    have carried := Cost.mapState (Q := SuccessTameTick w e sig b p c (pidCounter f))
      (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = c6iMetalLayout.slotPml4 p)
      plan ⟨src.mem,sel.root⟩ (by
        intro t a z o _ hit cur
        exact ⟨SuccessTameTick.ofLog ready.world hit cur.1 cur.2,
          hit.1.1.1.retain cur.1,hit.1.1.1.root.trans cur.2⟩)
    apply ((Cost.history carried).toPrefix.map (Q := ForkPrior)
      (fun _ _ _ _ _ s => ⟨trivial,s.1.secure.kernel.priv.1,s.2⟩)).weaken
    rintro l d ⟨span,lo,⟨rd,st,kd,dd,z,reply,mt,stable⟩,res,_⟩
    exact ⟨h,x,c,src,by omega,res,kd,dd,z,⟨rd,st,mt,stable⟩,.inl ⟨ok,span,reply⟩⟩
  obtain ⟨n,big,track⟩ := beforeFailure ready.world src.copy dz ok
  have plan := ForkTrackF.follow (i := k) (sig := sig) track
    (Direct.UserImage.journal_protects ready.world c) (kernelHandler he) ready sel.kernel (.refl _)
    (.refl _) (HighCert.policyBacking f.cpu.external Direct.HighCert.Policy.none)
    ⟨trivial,fun _ hp => hp⟩ (fun q => pauseAvoid q)
  have carried := Cost.costCarry
    (X := fun t a _ _ => BootPair.ModelReplay w e sig t a ∧ SysTransition.ReadsAt e sig t a)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = c6iMetalLayout.slotPml4 p)
    plan ⟨src.mem,sel.root⟩ (by
      intro t a d o _ chk cur
      exact ⟨⟨chk.1.1.modelReplay cur.1,copyReads chk cur.2⟩,
        chk.1.1.retain cur.1,chk.1.1.root.trans cur.2⟩)
  have rich := Cost.map carried fun _ _ _ _ _ hit =>
    CopyTameTick.ofLog (model := b) ready.world hit.1 hit.2.1 hit.2.2
  apply ((Cost.history rich).toPrefix.map (Q := ForkPrior)
    (fun _ _ _ _ _ s => ⟨trivial,s.1.1.1.1.priv.1,s.2⟩)).weaken
  rintro l d ⟨span,lo,⟨_,rd,st,kd,dd,z,reply,mt,stable⟩,res,_⟩
  exact ⟨h,x,c,src,by omega,res,kd,dd,z,⟨rd,st,mt,stable⟩,.inr ⟨ok,span,reply⟩⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
