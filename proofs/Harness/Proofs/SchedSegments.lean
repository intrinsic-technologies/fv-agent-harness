import Harness.Proofs.SchedSegOps
import Harness.Proofs.SchedPriv
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}
open Pipes Loop
variable {l u : Nat} {sp ret w : Word} {d : BitVec 5} {slot : Fin 16}

namespace Sched
open SchedVendor

structure Selectors where
  ds : Segment
  es : Segment
  fs : Segment
  gs : Segment

def segs {α} (s : X86.State α) := Selectors.mk s.DS s.ES s.FS s.GS
noncomputable def clearSeg (d : DataSegment) (g : Selectors) : Selectors :=
  match d with
  | .ds => { g with ds := nullDataSegment g.ds }
  | .es => { g with es := nullDataSegment g.es }
  | .fs => { g with fs := nullDataSegment g.fs }
  | .gs => { g with gs := nullDataSegment g.gs }

def setSeg (gs : Bool) (s : Selectors) (v : Segment) :=
  if gs then {s with gs := v} else {s with fs := v}

theorem Put.segments (h : Put r k root p d w) :
    segs (stage r (k+1)) = segs (stage r k) := congrArg (segs (α := Unit)) h.fixed

def clearIP : DataSegment → Word
  | .ds => 0x2074fc | .es => 0x2074fe | .fs => 0x207500 | .gs => 0x207502
def wrIP (gs : Bool) : Word := if gs then 0x20751d else 0x207512

structure MsrOK (s : Cpu) : Prop where
  pe : s.CR0.extractLsb' 0 1 = 1
  vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation
  canonical : isCanonical48 (msrValue s) = true

theorem liveHooks (r : KernelRun) (k : Nat) (gs : Bool) (s : Cpu) (w : Word)
    (canonical : isCanonical48 w = true) :
    ∃ v, Set_Segment_Base w (if gs then s.GS else s.FS) = .ok v ∧
      @BaseMSRHooks (binding r k) gs s w v := by
  letI := binding r k
  have existsSet (seg : Segment) : ∃ v, Set_Segment_Base w seg = .ok v := by
    simp only [Set_Segment_Base,Segment_Descriptor.setBase.partial,
      Descriptor_High.setBase_High.partial,x86_runtime,pure_bind]
    exact ⟨_,rfl⟩
  obtain ⟨v,set⟩ := existsSet (if gs then s.GS else s.FS)
  refine ⟨v,set,?_,?_,?_⟩
  · cases gs <;> change (Except.ok (isCanonical48 w),s) = _ <;> rw [canonical]
  · cases gs <;> rfl
  · cases gs
    · change (match Set_Segment_Base w s.FS with
          | Except.ok seg => (Except.ok (), {s with FS := seg})
          | Except.error e => (Except.error (X86.Runtime.Error.widen e), s)) = _
      change Set_Segment_Base w s.FS = .ok v at set
      rw [set]
      rfl
    · change (match Set_Segment_Base w s.GS with
          | Except.ok seg => (Except.ok (), {s with GS := seg})
          | Except.error e => (Except.error (X86.Runtime.Error.widen e), s)) = _
      change Set_Segment_Base w s.GS = .ok v at set
      rw [set]
      rfl

structure Hardware (r : KernelRun) : Prop where
  control : ∀ {k root}, Here r k root 0x2074ec → ControlOK (stage r k)
  save : ∀ {k root i}, Here r k root 0x2074b0 → R r k 7 = proc i → @SaveOK (binding r k) (stage r k)
  restore : ∀ {k root i}, Here r k root 0x2074c0 → R r k 7 = proc i → @RestoreOK (binding r k) (stage r k)
  clear : ∀ {k root} (d : DataSegment), Here r k root (clearIP d) →
    (stage r k).CR0.extractLsb' 0 1 = 1 ∧ IsDataDescriptor (d.field (stage r k))
  msr : ∀ {k root} (gs : Bool), Here r k root (wrIP gs) →
    MsrOK (stage r k)

theorem clearStep (o : Ordinary r) (hw : Hardware r) (d : DataSegment)
    (h : Here r k root (clearIP d)) (ax : R r k 0 = 0) :
    PrivKeep r k root (clearIP d + 2) ∧
    segs (stage r (k+1)) = clearSeg d (segs (stage r k)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  have b := h.dest.ready
  have part : Slice (clearIP d) [0x8e,d.modRM] := by
    cases d
    · exact bytes2074fc
    · exact bytes2074fe
    · exact bytes207500
    · exact bytes207502
  obtain ⟨pe,desc⟩ := hw.clear d h
  have step := clear_data_segment_step _ _ h.dest.pc b.toReady d pe
    (by rw [show (stage r k).GPR[0] = 0 from ax]; rfl) desc
    (part.fetch h.dest.code).bytesAt (by change _ ≤ 2^32; cases d <;> decide)
  let t := retEntry (d.clear (transferInput (stage r k) 2))
  have ok : Active root t := by
    cases d <;> exact activeChange b rfl b.dsCode b.dsData b.cr3eq b.kernelRoot b.tables
  have pc : t.RIP = (clearIP d + (2 : Word) : Word) := by
    have rip := h.dest.pc
    cases d <;> simp [t,DataSegment.clear,retEntry,finishStep,finishDecoded,transferInput,withNextIP,
      afterFetches,beforeFetch,resetStepFields,b.running.msr,rip]
  have mem : t.external = (stage r k).external := by cases d <;> rfl
  obtain ⟨walk,res⟩ := special (A := noWrite) (t := t) o h.bank h.dest.covered step ok pc
    (congrArg Uart.Bus.writesRev mem) (by rw [mem]; exact fun _ h => h)
    (fun _ e => False.elim e) (by rw [mem]; intros; rfl)
    (by cases d <;> exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩)
  refine ⟨⟨walk,fun j => ?_⟩,?_⟩
  · unfold R
    rw [res.next o]
    cases d <;> rfl
  · rw [res.next o]
    cases d <;> rfl

theorem msrStep (o : Ordinary r) (hw : Hardware r) (gs : Bool)
    (h : Here r k root (wrIP gs)) (cx : R r k 1 = (segmentMsrIndex gs).setWidth 64)
    (val : msrValue (stage r k) = w) :
    PrivKeep r k root (wrIP gs + 2) ∧ ∃ v,
      Set_Segment_Base w (if gs then (segs (stage r k)).gs else (segs (stage r k)).fs) = .ok v ∧
      segs (stage r (k+1)) = setSeg gs (segs (stage r k)) v := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  have b := h.dest.ready
  have part : Slice (wrIP gs) [0x0f,0x30] := by cases gs; exact bytes207512; exact bytes20751d
  obtain ⟨pe,vmx,canon⟩ := hw.msr gs h
  obtain ⟨v,set,hooks⟩ := liveHooks r k gs (transferInput (stage r k) 2) _ canon
  have step := wrmsr_segment_step gs _ _ h.dest.pc b.toReady b.kernel pe vmx
    (by rw [show (stage r k).GPR[1] = _ from cx]; cases gs <;> rfl) v hooks
    (part.fetch h.dest.code).bytesAt (by change _ ≤ 2^32; cases gs <;> decide)
  let t := retEntry (installSegment gs (transferInput (stage r k) 2) v)
  have ok : Active root t := by
    cases gs <;> exact activeChange b rfl b.dsCode b.dsData b.cr3eq b.kernelRoot b.tables
  have pc : t.RIP = (wrIP gs + (2 : Word) : Word) := by
    have rip := h.dest.pc
    cases gs <;> simp [t,installSegment,retEntry,finishStep,finishDecoded,transferInput,withNextIP,
      afterFetches,beforeFetch,resetStepFields,b.running.msr,rip]
  have mem : t.external = (stage r k).external := by cases gs <;> rfl
  obtain ⟨walk,res⟩ := special (A := noWrite) (t := t) o h.bank h.dest.covered step ok pc
    (congrArg Uart.Bus.writesRev mem) (by rw [mem]; exact fun _ h => h)
    (fun _ e => False.elim e) (by rw [mem]; intros; rfl)
    (by cases gs <;> exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩)
  refine ⟨⟨walk,fun j => ?_⟩,v,by rw [←val]; exact set,?_⟩
  · unfold R
    rw [res.next o]
    cases gs <;> rfl
  · rw [res.next o]
    cases gs <;> rfl

private theorem msrValue_parts (x : BitVec 64) :
    Runtime.concatBits (leftSize := 32) (rightSize := 32)
      ((x >>> 32).extractLsb' 0 32) ((x.setWidth 32).setWidth 64 |>.extractLsb' 0 32) = x := by
  refine Eq.trans (ofNat_shiftLeft_add_eq_append_any
    ((x >>> 32).extractLsb' 0 32) ((x.setWidth 32).setWidth 64 |>.extractLsb' 0 32)) ?_
  bv_kernel

def Installed (s : Cpu) (v : Word) :=
  s.DS.selector = 0 ∧ s.ES.selector = 0 ∧ s.FS.selector = 0 ∧ s.GS.selector = 0 ∧
  Get_Segment_Base s.FS = .ok v ∧ Get_Segment_Base s.GS = .ok 0

theorem installedBase {s t : Segment} (h : Set_Segment_Base w (nullDataSegment s) = .ok t) :
    t.selector = 0 ∧ Get_Segment_Base t = .ok w := by
  obtain ⟨v,eq,base⟩ := Harness.Proofs.KernelSupport.TrapsPio.setSegmentBase_getSegmentBase
    w (nullDataSegment s) 0 0 rfl rfl
  refine ⟨?_,by rw [h] at eq; cases eq; exact base⟩
  simp only [Set_Segment_Base, Segment_Descriptor.setBase.partial,
    Descriptor_High.setBase_High.partial, x86_runtime, pure_bind] at h
  cases h
  rfl

theorem sameInstalled (eq : segs t = segs s) (prior : Installed s w) : Installed t w := by
  change (segs t).ds.selector = 0 ∧ (segs t).es.selector = 0 ∧ (segs t).fs.selector = 0 ∧
    (segs t).gs.selector = 0 ∧ Get_Segment_Base (segs t).fs = .ok w ∧ Get_Segment_Base (segs t).gs = .ok 0
  rw [eq]
  exact prior

theorem segmentSteps (o : Ordinary r) (hw : Hardware r) (h : Here r k root 0x2074fa) :
    Walk r k (k+14) root 0x20751f noWrite ∧
    (∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → R r (k+14) j = R r k j) ∧
    Installed (stage r (k+14)) (R r k 7) := by
  have e0 := op2074fa o h
  obtain ⟨e1,s1⟩ := clearStep o hw .ds e0.atEnd e0.val
  obtain ⟨e2,s2⟩ := clearStep o hw .es e1.atEnd ((e1.regs 0).trans e0.val)
  obtain ⟨e3,s3⟩ := clearStep o hw .fs e2.atEnd ((e2.regs 0).trans ((e1.regs 0).trans e0.val))
  obtain ⟨e4,s4⟩ := clearStep o hw .gs e3.atEnd (by rw [e3.regs,e2.regs,e1.regs,e0.val])
  have e5 := op207504 o e4.atEnd
  have e6 := op207509 o e5.atEnd
  have e7 := op20750b o e6.atEnd
  have e8 := op20750e o e7.atEnd
  obtain ⟨e9,fs,fsSet,s9⟩ := msrStep (w := R r k 7) o hw false e8.atEnd
    (by rw [e8.other 1 (by decide),e7.other 1 (by decide),e6.other 1 (by decide),e5.val]; rfl) (by
      change Runtime.concatBits (leftSize := 32) (rightSize := 32)
        ((R r (k+9) 2).extractLsb' 0 32) ((R r (k+9) 0).extractLsb' 0 32) = _
      rw [e8.val,e7.val,e8.other 0 (by decide),e7.other 0 (by decide),e6.val,
        e6.other 7 (by decide),e5.other 7 (by decide),e4.regs,e3.regs,e2.regs,e1.regs,
        e0.other 7 (by decide)]
      exact msrValue_parts _)
  have e10 := op207514 o e9.atEnd
  have e11 := op207519 o e10.atEnd
  have e12 := op20751b o e11.atEnd
  obtain ⟨e13,gs,gsSet,s13⟩ := msrStep (w := 0) o hw true e12.atEnd
    (by rw [e12.other 1 (by decide),e11.other 1 (by decide),e10.val]; rfl) (by
      change Runtime.concatBits (leftSize := 32) (rightSize := 32)
        ((R r (k+13) 2).extractLsb' 0 32) ((R r (k+13) 0).extractLsb' 0 32) = _
      rw [e12.val,e12.other 0 (by decide),e11.val]
      rfl)
  refine ⟨⟨e13.atEnd,?_⟩,?_,?_⟩
  · exact (((((((((((((e0.trail.trans e1.trail).trans e2.trail).trans e3.trail).trans e4.trail).trans e5.trail).trans e6.trail).trans e7.trail).trans e8.trail).trans e9.trail).trans e10.trail).trans e11.trail).trans e12.trail).trans e13.trail)
  · intro j x y z
    rw [e13.regs,
      e12.other j z,
      e11.other j x,
      e10.other j y,
      e9.regs,
      e8.other j z,
      e7.other j z,
      e6.other j x,
      e5.other j y,
      e4.regs,
      e3.regs,
      e2.regs,
      e1.regs,
      e0.other j x]
  · rw [e8.segments,e7.segments,e6.segments,e5.segments,s4,s3,s2,s1,e0.segments] at fsSet s9
    rw [e12.segments,e11.segments,e10.segments,s9] at gsSet s13
    have f := installedBase (s := (stage r k).FS) (t := fs) (w := R r k 7) fsSet
    have g := installedBase (s := (stage r k).GS) (t := gs) (w := 0) gsSet
    change (segs (stage r (k+14))).ds.selector = 0 ∧ (segs (stage r (k+14))).es.selector = 0 ∧
      (segs (stage r (k+14))).fs.selector = 0 ∧ (segs (stage r (k+14))).gs.selector = 0 ∧
      Get_Segment_Base (segs (stage r (k+14))).fs = .ok _ ∧
      Get_Segment_Base (segs (stage r (k+14))).gs = .ok 0
    rw [s13]
    exact ⟨rfl,rfl,f.1,g.1,f.2,g.2⟩

end Sched
end JobChannel.HTTPS.Agent.Low
