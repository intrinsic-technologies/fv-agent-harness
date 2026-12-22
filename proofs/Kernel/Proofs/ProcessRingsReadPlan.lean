import Kernel.Proofs.ProcessRingsReadTail

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {K : Addr → Prop} {J : Addr → UInt8 → Prop}
  {a c d start : PlatformState} {o : StepObs} {j n t u : Nat}
  {Q : View → Prop} {P : Check} {test : CopyGuard.Caller.Test} {pending : Bool}

abbrev ReadResult (w : InitialWorld) (e : PlatformEnv) (start : PlatformState)
    (Q : View → Prop) : Resume.Post :=
  fun _ c => HighCert.TrapResult (fun _ => False) w e start Q c ∧
    Direct.SysTransition.kernelCode c.cpu.CS

theorem finishRead (keep : ReadKeep K) (handler : Trap.Handler w e sig)
    (safe : Direct.HighCert.Protects w J)
    (outside : ∀ {k : Nat} {y : PlatformState}, StackCopy.awayEntries y.cpu.RIP = true →
      test e sig k y)
    (pre : Span e sig P u start j a)
    (prefixResult : ReadResult w e start (SysRead.ReadStop true Q) j a) :
    CopyGuard.Caller.PlanCost test e sig (ReadRowCheck C K J w e sig u start) 16 j a
      (ReadResult w e start Q) := by
  obtain ⟨⟨ready,seg,kept,data,cache,back,y,stop,same,fr⟩,kc⟩ := prefixResult
  unfold SysRead.ReadStop at stop
  rw [ite_eq_left rfl] at stop
  obtain ⟨p,len,s,ret,x,pc,ptr,bx,pos,cap,le,call,st,sp,words,done⟩ := stop
  have entry : ConsumeEntry p len y := ⟨pc,ptr,bx,pos,cap,le⟩
  have read := consumeLocalU (C := C) (j := j) (test := test) (keep.avoid p) handler safe
    ready seg same fr kc entry outside
  refine CopyGuard.Caller.PlanCost.bind (m := 10)
    (CopyGuard.Caller.PlanCost.map read (fun _ _ _ _ _ step => step.rowCheck pre)) ?_
  rintro l b ⟨⟨post,seg',kept',data',cache',back',z,commit,same',fr'⟩,kc'⟩
  have tail := readReturnTrack (w := w) (C := C) (J := J) keep call st sp words bx commit done
  have guard : StackCopy.Certifies test (fun _ => False) Trap.Segments w
      (fun _ => False) e sig := ⟨outside,fun h => h.elim⟩
  have path := followCodeUK (I := fun _ _ => True) (i := l)
    (ATrackUS.trapCodeS (e := e) (sig := sig) tail)
    handler post seg' same' fr' safe Direct.HighCert.Policy.none trivial
    (fun pause => TameKcS.pause pause keep.nmi) kc' guard
  refine CopyGuard.Caller.PlanCost.weaken (CopyGuard.Caller.PlanCost.map path
    (fun _ _ _ _ _ step => CodeCheck.readRows ready.world keep step)) ?_
  rintro _ _ ⟨⟨_,last,segments,kept'',data'',cache'',back'',result⟩,code⟩
  exact ⟨⟨last,segments,(kept.trans kept').trans kept'',(data.trans data').trans data'',
    (cache.trans cache').trans cache'',fun q hq => back'' q (back' q (back q hq)),result⟩,code⟩

theorem extendRead (keep : ReadKeep K) (handler : Trap.Handler w e sig)
    (safe : Direct.HighCert.Protects w J)
    (outside : ∀ {k : Nat} {y : PlatformState}, StackCopy.awayEntries y.cpu.RIP = true →
      test e sig k y)
    (cast : ∀ {t c d o}, ReadRowCheck C K J w e sig u start t c d o → P t c d o)
    (initial : CopyGuard.Caller.PlanCost test e sig P n u start
      (ReadResult w e start (SysRead.ReadStop pending Q)))
    (positive : pending = false → 0 < n) :
    ∃ m, 0 < m ∧ CopyGuard.Caller.PlanCost test e sig P m u start (ReadResult w e start Q) := by
  cases pending
  · exact ⟨n,positive rfl,initial⟩
  refine ⟨n+16,by omega,CopyGuard.Caller.PlanCost.bind
    (CopyGuard.Caller.PlanCost.history initial) ?_⟩
  rintro _ _ ⟨pre,_,post⟩
  exact CopyGuard.Caller.PlanCost.map
    (finishRead (C := C) (test := test) keep handler safe outside pre post)
    fun _ _ _ _ _ step => cast step

theorem extendReadPlain (keep : ReadKeep K) (handler : Trap.Handler w e sig)
    (safe : Direct.HighCert.Protects w J)
    (cast : ∀ {t c d o}, ReadRowCheck C K J w e sig u start t c d o → P t c d o)
    (initial : Resume.PlanCost e sig P n u start
      (ReadResult w e start (SysRead.ReadStop pending Q)))
    (positive : pending = false → 0 < n) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig P m u start (ReadResult w e start Q) := by
  obtain ⟨m,hm,plan⟩ := extendRead (C := C) (P := P) (pending := pending) (Q := Q)
    (test := fun _ _ _ _ => True)
    keep handler safe (fun _ => trivial) cast
    (initial.map fun _ _ _ _ _ step => ⟨step,trivial⟩) positive
  exact ⟨m,hm,Resume.PlanCost.map plan fun _ _ _ _ _ step => step.1⟩

theorem CodeCheck.readRowsR (hw : valid w) (keep : ReadKeep K)
    (h : CodeCheck (fun _ => False) J w e sig (TameKcR C K e sig) t c d o) :
    CodeCheck (fun _ => False) J w e sig
      (WithRows (TameKcR C (NonRow K) e sig) w e sig u start) t c d o := by
  have tame := h.check
  exact ⟨⟨h.1.1,tame.nonRow,LocalRowEdge.ofTrap hw h.1.1.1
    (fun q v mem hq => tame.1.1 q v mem (keep.park q hq))⟩,h.2⟩

theorem CodeCheck.readRowsX (hw : valid w) (keep : ReadKeep K)
    (h : CodeCheck (fun _ => False) J w e sig (WithRx (TameKcR C K e sig)) t c d o) :
    CodeCheck (fun _ => False) J w e sig
      (WithRx (WithRows (TameKcR C (NonRow K) e sig) w e sig u start)) t c d o :=
  ⟨⟨h.1.1,(CodeCheck.readRowsR hw keep (CodeCheck.dropRx h) (u := u) (start := start)).check,
    h.1.2.2⟩,h.2⟩

theorem ReadRowCheck.toX (h : ReadRowCheck C K J w e sig u start t c d o) :
    CodeCheck (fun _ => False) J w e sig
      (WithRx (WithRows (TameKcR C (NonRow K) e sig) w e sig u start)) t c d o :=
  ⟨⟨h.1.1,⟨h.1.2.1.1.1,h.1.2.1.2⟩,h.1.2.2⟩,h.2⟩

theorem ReadRowCheck.toR (h : ReadRowCheck C K J w e sig u start t c d o) :
    CodeCheck (fun _ => False) J w e sig
      (WithRows (TameKcR C (NonRow K) e sig) w e sig u start) t c d o :=
  CodeCheck.dropRx (ReadRowCheck.toX h)

end Kernel.Proofs.Direct.SlotModel.SysTransition
