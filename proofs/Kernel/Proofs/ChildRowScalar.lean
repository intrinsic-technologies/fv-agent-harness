import Kernel.Proofs.ChildRowScalarEdges

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions (awsInterruptProfile)
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.ProcessPipeVector.Rows
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {J : Addr → UInt8 → Prop} {a start : PlatformState}
  {j u : Nat} {i : Fin 16} {P : Check} {s ret : Addr}

theorem runScalar {K L : Addr → Prop} {pending : Bool} {n : Nat}
    (consume : ReadCommit) (he : EnvValid c6iMetalLayout e)
    (ready : SlotModel.HighCert.Ready w e a) (seg : Trap.Segments a)
    (h : SysRead.Caller s ret (view a)) (hret : ret ≠ 0x202520)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS)
    (cert : SlotModel.HighCert.ATrackTP w C K (fun _ => False)
      (SlotModel.UserCopy.Bulk.slotStores true i) n (view a) (Cut pending i s ret (view a)))
    (stack : ∀ q, K q → ¬ StackCopy.KStack q)
    (nmi : ∀ q, K q → ¬ NmiFrameBytes awsInterruptProfile q)
    (avoid : ∀ p, ReadAvoid L p)
    (passive : ∀ {t c d o}, CodeCheck (fun _ => False)
      (SlotModel.UserCopy.Bulk.slotStores true i) w e sig (TameKcR C K e sig) t c d o → P t c d o)
    (active : ∀ {p l b t c d o}, Span e sig P j a l b →
      ChildVector.selected16 (view a).ram i (view a).regs[6] p false →
      CommitCheck C L (SlotModel.UserCopy.Bulk.slotStores true i) w e sig p l b t c d o →
      P t c d o) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig P m j a
      (ReadResult w e a (SysRead.Post i s ret (view a))) := by
  have pos : pending = false → 0 < n := by
    rintro rfl
    rcases n with _ | n
    · cases cert with
      | done p =>
        change SysRead.Post i s ret (view a) (view a) at p
        exact absurd (p.back.pc.symm.trans h.pc) hret
    · omega
  have handler : Trap.Handler w e sig := Trap.handler he
  have safe := SlotModel.UserCopy.Bulk.slotStores.protects ready.world true i
  have code := ATrackTP.trapCodeR (e := e) (sig := sig) cert
  have path := followCodeK (I := fun _ _ => True) (i := j) code handler
    ready seg (.refl _) (.refl _) safe Direct.HighCert.Policy.none trivial
    (fun irq => TameKcR.pause irq nmi) kc
  have initial : Resume.PlanCost e sig P n j a
      (ReadResult w e a (Cut pending i s ret (view a))) := by
    refine (path.map (Q := P) (fun _ _ _ _ _ step => passive step)).weaken ?_
    rintro _ _ ⟨⟨_,res⟩,code⟩
    exact ⟨res,code⟩
  cases pending
  · exact ⟨n,pos rfl,initial⟩
  refine ⟨n+16,by omega,Resume.PlanCost.bind (m := 16) initial.history ?_⟩
  rintro l b ⟨pre,_,⟨⟨ready',seg',kept,data,cache,back,y,stop,same,fr⟩,kc'⟩⟩
  change SysRead.ReadStop true (SysRead.Post i s ret (view a)) y ∧
    Decoded i (view a) y at stop
  obtain ⟨stop,lookup⟩ := stop
  unfold SysRead.ReadStop at stop
  rw [ite_eq_left rfl] at stop
  obtain ⟨p,len,sp,ret',x,pc,ptr,bx,pos',cap,le,call,st,rsp,words,done⟩ := stop
  have entry : ConsumeEntry p len y := ⟨pc,ptr,bx,pos',cap,le⟩
  have read := consume (C := C) (j := l) (test := fun _ _ _ _ => True)
    (avoid p) handler safe ready' seg' same fr kc' entry (fun _ => trivial)
  refine Resume.PlanCost.bind (m := 10)
    (Resume.PlanCost.map read (Q := P)
      (fun _ _ _ _ _ step => active pre (lookup p ptr) step.1)) ?_
  rintro k c ⟨⟨post,seg'',kept',data',cache',back',z,commit,same',fr'⟩,kc''⟩
  have tail := returnRead (w := w) (C := C) (J := SlotModel.UserCopy.Bulk.slotStores true i)
    stack call st rsp words bx commit done
  have guard : StackCopy.Certifies (fun _ _ _ _ => True) (fun _ => False) Trap.Segments w
      (fun _ => False) e sig := ⟨fun _ => trivial,fun h => h.elim⟩
  have path' := followCodeUK (I := fun _ _ => True) (i := k)
    (ATrackUS.trapCodeS (e := e) (sig := sig) tail)
    handler post seg'' same' fr' safe Direct.HighCert.Policy.none trivial
    (fun pause => TameKcS.pause pause nmi) kc'' guard
  refine Resume.PlanCost.weaken (Resume.PlanCost.map path' ?_) ?_
  · intro t d f o _ step
    have code := step.1
    exact passive ⟨⟨code.1.1,code.1.2.1.1⟩,code.2⟩
  rintro _ _ ⟨⟨_,last,segments,kept'',data'',cache'',back'',result⟩,code⟩
  exact ⟨⟨last,segments,(kept.trans kept').trans kept'',(data.trans data').trans data'',
    (cache.trans cache').trans cache'',fun q hq => back'' q (back' q (back q hq)),result⟩,code⟩

theorem scalar : ScalarLink := by
  intro consume lookup w e sig C i s ret j a he ready seg Ci h st ctx fs arg hret kc
  obtain ⟨pending,n,cert⟩ := lookup ready.world Ci h st ctx fs arg
  exact runScalar (sig := sig) (j := j) (i := i) (C := C)
    (P := Checks true w e sig C (SlotModel.UserCopy.Bulk.slotStores true i)
      i (view a) false j a) consume he ready seg h hret kc cert
    (fun _ hp => ChildKeep.ParkKeep.kstack hp) (fun _ hp => ChildKeep.ParkKeep.nmi hp)
    ReadKeep.parked.avoid (fun step => passiveRead ready.world step)
    (fun pre selected step => activeRead pre selected step)

end Kernel.Proofs.Direct.ChildRow
