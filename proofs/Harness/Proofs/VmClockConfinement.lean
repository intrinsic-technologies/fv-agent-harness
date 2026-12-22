import Harness.Proofs.VmSyscalls
import X86Proofs.Instructions.Div.Generated.R.Triple
import X86Proofs.Instructions.Mul.Generated.R.Triple
import Harness.Proofs.CopyBridge
import X86Proofs.Instructions.Sub.Generated.Imm32.Triple
import X86Proofs.Instructions.Rol.Generated.R.Triple
import Harness.Proofs.FdConfinement
import Harness.Proofs.CopyProcedure
import Harness.Proofs.CopyFault
import Harness.Proofs.UaccessFault

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

open Channel
open _root_.JobChannel.Harness (chunkMax)

def tableSpan (s : Fin 16) (y : Nat) := area (c6iMetalLayout.slotPml4 s) 0x48000 y
def dataSpan (s : Fin 16) (y : Nat) := area (c6iMetalLayout.slotBase s) (c6iMetalLayout.slotSize s) y
def pteSpan (s : Fin 16) (y : Nat) := area (Transfer.ptBase s) ((16384 + Hybrid.hugePages s)*8) y

def allowed (s : Fin 16) (sp : Word) (y : Nat) : Prop :=
  localStack sp y ∨ area (field s 736) 8 y ∨ area (field s 752) 16 y ∨
  (0x629940 ≤ y ∧ y < 0x629968) ∨ (0x629980 ≤ y ∧ y < 0x62a980) ∨
  pteSpan s y ∨ dataSpan s y

structure Preserved (r : KernelRun) (k l : Nat) (s : Fin 16) : Prop where
  confined : ConfinedFds (M r k) → ConfinedFds (M r l)
  fds : ∀ j fd, fdWord (M r l) j fd = fdWord (M r k) j fd
  authority : ∀ j off, off = 704 ∨ off = 708 ∨ off = 712 →
    D r l (field j off) 32 = D r k (field j off) 32
  otherProcs : ∀ j, s ≠ j → ∀ x : Word, area (proc j) 912 x.toNat → (M r l)[x]? = (M r k)[x]?
  spaces : ∀ j, s ≠ j → ∀ x : Word, tableSpan j x.toNat ∨ dataSpan j x.toNat →
    (M r l)[x]? = (M r k)[x]?
  ofiles : ∀ x : Word, 0x211d60 ≤ x.toNat → x.toNat < 0x212960 → (M r l)[x]? = (M r k)[x]?
  pipes : ∀ x : Word, 0x212960 ≤ x.toNat → x.toNat < 0x222ae0 → (M r l)[x]? = (M r k)[x]?
  inodes : ∀ x : Word, 0x222ae0 ≤ x.toNat → x.toNat < 0x4292e0 → (M r l)[x]? = (M r k)[x]?
  quiet : ∀ j, k ≤ j → j < l → NoIssue r j
  waits : ∀ b n t, k = b+n → l = b+t → Frames r b n → Waits r b n t

private theorem bounds (s : Fin 16) :
    0x1a00000 ≤ (c6iMetalLayout.slotPml4 s).toNat ∧
    (c6iMetalLayout.slotPml4 s).toNat + 0x48000 ≤ 0x21a00000 ∧
    (Transfer.ptBase s).toNat = (c6iMetalLayout.slotPml4 s).toNat + 0x3000 ∧
    2^32 ≤ (c6iMetalLayout.slotBase s).toNat := by revert s; decide +kernel

private theorem separate (s j : Fin 16) (ne : s ≠ j) :
    ((c6iMetalLayout.slotPml4 s).toNat + 0x48000 ≤ (c6iMetalLayout.slotPml4 j).toNat ∨
     (c6iMetalLayout.slotPml4 j).toNat + 0x48000 ≤ (c6iMetalLayout.slotPml4 s).toNat) ∧
    ((c6iMetalLayout.slotBase s).toNat + c6iMetalLayout.slotSize s ≤ (c6iMetalLayout.slotBase j).toNat ∨
     (c6iMetalLayout.slotBase j).toNat + c6iMetalLayout.slotSize j ≤ (c6iMetalLayout.slotBase s).toNat) := by
  revert s j; decide +kernel

private theorem lowAllowed {y : Nat} (hit : allowed slot sp y) (lo : y < 0x629940) :
    (0x20d210 + 912*slot.val + 736 ≤ y ∧ y < 0x20d210 + 912*slot.val + 744) ∨
    (0x20d210 + 912*slot.val + 752 ≤ y ∧ y < 0x20d210 + 912*slot.val + 768) := by
  have := bounds slot
  unfold allowed localStack pteSpan dataSpan area at hit
  rw [fieldNat _ (by decide),fieldNat _ (by decide)] at hit
  omega

private theorem untouched {y : Nat} (lo : 0x211d60 ≤ y) (hi : y < 0x4292e0) :
    ¬ allowed slot sp y := by
  intro hit
  have := lowAllowed hit (by omega)
  omega

private theorem stationaryOfPipeEq {step : Nat}
    (h : ∀ x : Word, 0x212960 ≤ x.toNat → x.toNat < 0x222ae0 →
      (r.state (step + 1)).cpu.external[x]? = (r.state step).cpu.external[x]?)
    (e : Harness.Pipe) : Pipes.Stationary r step e := by
  have bd : 0x212960 ≤ (Pipes.base e).toNat ∧ (Pipes.base e).toNat + 4120 ≤ 0x222ae0 := by
    cases e <;> decide
  have count := Pipes.countVal e
  have hbyte (p : Word) (hlo : 0x212960 ≤ p.toNat) (hhi : p.toNat < 0x222ae0) :
      ramReadByte (r.state (step + 1)).cpu.external p = ramReadByte (r.state step).cpu.external p :=
    congrArg (fun o : Option UInt8 => o.getD 0) (h p hlo hhi)
  have hword (p : Word) (hlo : 0x212960 ≤ p.toNat) (hhi : p.toNat + 4 ≤ 0x222ae0) :
      ramReadU32 (r.state (step + 1)).cpu.external p = ramReadU32 (r.state step).cpu.external p :=
    Pipes.word_congr fun i hi => hbyte _ (by rw [Pipes.small_add (by omega)]; omega)
      (by rw [Pipes.small_add (by omega)]; omega)
  constructor
  · exact congrArg (fun w : UInt32 => w == 1) (hword (Pipes.base e) (by omega) (by omega))
  · exact congrArg UInt32.toNat (hword (Pipes.base e + 16) (by omega) (by omega))
  · intro i hi
    have addr := Pipes.cellVal e hi
    unfold chunkMax at hi
    exact hbyte (Pipes.cell e i) (by omega) (by omega)

private theorem waitsOfTrail {b t : Nat} (tr : Trail r (b+n) (b+t) (allowed slot sp))
    (fr : Frames r b n) : Waits r b n t := by
  have le : n ≤ t := Nat.le_of_add_le_add_left tr.order
  have walk (u : Nat) (lo : n ≤ u) (hi : u ≤ t) : Waits r b n u := by
    induction lo with
    | refl => exact .refl fr
    | @step d hd rec =>
      have a := rec (by omega)
      have := a.order
      have stat : ∀ e, Stationary r (b+d) e := stationaryOfPipeEq fun x h1 h2 =>
        tr.tick (b+d) (by omega) (by omega) x (by omega) (untouched (by omega) (by omega))
      exact a.add (.of_all a.frames stat) (tr.quiet (b+d) (by omega) (by omega))
  exact walk t le (by omega)
theorem preserved {A : Nat → Prop} (tr : Trail r k l A)
    (incl : ∀ y, A y → allowed slot sp y) (room : sp.toNat ≤ 0x1600000) :
    Preserved r k l slot := by
  have walk := tr.widen incl
  have procs (j : Fin 16) (y : Nat) (lo : 0x20d210 + 912*j.val ≤ y)
      (hi : y < 0x20d210 + 912*j.val + 912)
      (off : slot ≠ j ∨ y < 0x20d210 + 912*j.val + 736 ∨ 0x20d210 + 912*j.val + 768 ≤ y) :
      ¬ allowed slot sp y := by
    intro e
    have m := lowAllowed e (by omega)
    rcases off with ne|h|h
    · have : slot.val ≠ j.val := fun eq => ne (Fin.ext eq)
      omega
    · omega
    · omega
  have cell (j : Fin 16) (fd : Fin 32) (n : Nat) (hn : n ≤ 32) :
      D r l (fdAddr j fd) n = D r k (fdAddr j fd) n := by
    have := fdAddr_val j fd
    apply walk.read _ _ (by omega)
    intro y hy
    unfold area at hy
    exact procs j y (by omega) (by omega) (.inr (.inr (by omega)))
  have regionEq (x : Word) (lo : 0x211d60 ≤ x.toNat) (hi : x.toNat < 0x4292e0) :=
    walk.byte x (.inl (by omega)) (untouched lo hi)
  refine ⟨?_,fun j fd => cell j fd 32 (by decide),?_,?_,?_,
    fun x lo hi => regionEq x lo (by omega),fun x lo hi => regionEq x (by omega) (by omega),
    fun x lo hi => regionEq x (by omega) hi,walk.quiet,?_⟩
  · intro old j fd d wr hof
    have obj : fdOfile (M r l) j fd = fdOfile (M r k) j fd :=
      congrArg BitVec.toNat (cell j fd 16 (by decide))
    have fl : fdFlags (M r l) j fd = fdFlags (M r k) j fd := by
      have := fdAddr_val j fd
      have addr : (fdFlagsAddr j fd).toNat = (fdAddr j fd).toNat + 2 := by
        rw [fdFlagsAddr_eq]; exact small_add (i := 2) (by omega)
      apply walk.read _ _ (by omega)
      intro y hy
      unfold area at hy
      exact procs j y (by omega) (by omega) (.inr (.inr (by omega)))
    rw [fl]
    exact old j fd d wr (obj.symm.trans hof)
  · intro j off ho
    have := fieldNat j (j := off) (by omega)
    apply walk.read _ _ (by omega)
    intro y hy
    unfold area at hy
    exact procs j y (by omega) (by omega) (.inr (.inl (by omega)))
  · intro j ne x hit
    unfold area at hit
    rw [procNat] at hit
    exact walk.byte x (.inl (by omega)) (procs j _ hit.1 hit.2 (.inl ne))
  · intro j ne x hit
    have bs := bounds slot
    have bj := bounds j
    have sep := separate slot j ne
    have cap := Hybrid.hugePages_le slot
    unfold tableSpan dataSpan area at hit
    apply walk.byte x (.inr (by unfold remoteByte; omega))
    unfold allowed pteSpan dataSpan localStack area
    rw [fieldNat _ (by decide),fieldNat _ (by decide)]
    omega
  · rintro b n t rfl rfl fr
    exact waitsOfTrail walk fr

theorem fsAllowed (s : Fin 16) (sp : Word) : ∀ y, fsMask s sp y → allowed s sp y := by
  rintro y (h|h)
  · exact .inr (.inl h)
  · exact .inl h

end VmClock
open VmClock

theorem sys_arch_prctl_confined (o : Ordinary r) (hw : FsHardware r)
    (h : Here r k root 0x2013a0) (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret)
    (room : Room sp 16) (low : ret.toNat < 2^32) (di : R r k 7 = proc slot) :
    ∃ l, Preserved r k l slot ∧
      if archRequest (R r k 6) (R r k 2) then
        Returned r k l root ret sp 0 (fsMask slot sp) ∧ FsEffect r k l slot (R r k 2)
      else Returned r k l root ret sp invalid noWrite := by
  obtain ⟨l,run⟩ := sys_arch_prctl o hw h ptr top room low di
  refine ⟨l,?_,run⟩
  have hi := room.hi
  split at run
  · exact preserved run.1.trail (fsAllowed slot sp) (by omega)
  · exact preserved (sp := sp) run.trail (fun _ e => False.elim e) (by omega)

theorem VmClock.unmapAllowed (s : Fin 16) (sp : Word) (bd : i+n ≤ 16384) :
    ∀ y, unmapMask s i n sp y → VmClock.allowed s sp y := by
  rintro y (stack|t)
  · exact .inl stack
  rcases touchedBounds s bd t with count|⟨_,_,pte⟩
  · right; right; left
    have a := fieldNat s (j := 752) (by decide)
    have b := fieldNat s (j := 760) (by decide)
    unfold area at *
    omega
  · right; right; right; right; right; left
    unfold pteSpan area
    unfold area at pte
    omega

theorem VmClock.hugeUnmapAllowed (s : Fin 16) (sp : Word) (bd : i+n ≤ Hybrid.hugePages s) :
    ∀ y, hugeUnmapMask s i n sp y → VmClock.allowed s sp y := by
  rintro y (stack|count|⟨j,_,lt,pde⟩)
  · exact .inl stack
  · right; right; left
    have a := fieldNat s (j := 752) (by decide)
    have b := fieldNat s (j := 760) (by decide)
    unfold area at *
    omega
  · right; right; right; right; right; left
    have cap := Hybrid.hugePages_le s
    have pos := (hugePdeBounds s (i := j) (by omega)).1
    have base : (Transfer.ptBase s).toNat = (c6iMetalLayout.slotPml4 s).toNat + 0x3000 :=
      Hybrid.addrNat s 0x3000 (by decide)
    unfold pteSpan area
    unfold area at pde
    omega

theorem sys_munmap_confined (o : Ordinary r) (hw : ReloadReady r) (base : IsRoot root)
    (h : Here r k root 0x201340) (ptr : R r k 4 = sp) (room : Room sp 64)
    (top : Contains (M r k) sp ret) (low : ret.toNat < 2^32) (di : R r k 7 = proc slot)
    (row : HugeData slot (M r k))
    (data : unmapValid (R r k 6) (R r k 2) →
      UnmapData r k slot (unmapIndex (R r k 6)) (unmapPages (R r k 2)))
    (huge : hugeRange slot (R r k 6) (R r k 2) → R r k 2 ≠ 0 →
      HugeUnmapData r k slot (hugeIndex (R r k 6)) (hugeCount (R r k 2))) :
    let i := unmapIndex (R r k 6)
    let n := unmapPages (R r k 2)
    let j := hugeIndex (R r k 6)
    let m := hugeCount (R r k 2)
    ∃ l, Preserved r k l slot ∧ if unmapValid (R r k 6) (R r k 2) then
      Returned r k l (afterRoot (M r k) slot root) ret sp 0 (unmapMask slot i n sp) ∧
        UnmapResult r k l slot i n ∧ R r l 5 = R r k 5
      else if hugeRange slot (R r k 6) (R r k 2) ∧ R r k 2 ≠ 0 then
        Returned r k l (afterRoot (M r k) slot root) ret sp 0 (hugeUnmapMask slot j m sp) ∧
          HugeUnmapResult r k l slot j m ∧ R r l 5 = R r k 5
      else Returned r k l root ret sp invalid (localStack sp) := by
  obtain ⟨l,run⟩ := sys_munmap o hw base h ptr room top low di row data huge
  refine ⟨l,?_,run⟩
  have hi := room.hi
  split at run
  · rename_i ok
    exact preserved run.1.trail (unmapAllowed slot sp (data ok).bd) (by omega)
  split at run
  · rename_i ok
    exact preserved run.1.trail (hugeUnmapAllowed slot sp (huge ok.1 ok.2).bd) (by omega)
  · exact preserved (sp := sp) run.trail (fun _ e => .inl e) (by omega)

theorem VmClock.mapAllowed (s : Fin 16) (sp : Word) (lt : i < 16384) :
    ∀ y, mapMask s i sp y → VmClock.allowed s sp y := by
  rintro y (stack|phys|pte|count)
  · exact .inl stack
  · obtain ⟨pos,budget⟩ := pageBudget s i lt
    exact .inr (.inr (.inr (.inr (.inr (.inr (by
      unfold dataSpan area
      unfold area physAt at phys
      omega))))))
  · have := pteNat s lt
    exact .inr (.inr (.inr (.inr (.inr (.inl (by
      unfold pteSpan area
      unfold area at pte
      omega))))))
  · right; right; left
    have a := fieldNat s (j := 752) (by decide)
    have b := fieldNat s (j := 760) (by decide)
    unfold area at *
    omega

theorem VmClock.vmAllowed (s : Fin 16) (sp : Word) (hi : n ≤ 16384) :
    ∀ y, vmMask s sp i n y → VmClock.allowed s sp y := by
  rintro y (stack|⟨j,_,lt,hit⟩)
  · exact .inl stack
  · exact mapAllowed s sp (i := j) (by omega) y (.inr hit)

theorem VmClock.hugeMapAllowed (s : Fin 16) (sp : Word) (lt : i < Hybrid.hugePages s) :
    ∀ y, hugeMapMask s i sp y → VmClock.allowed s sp y := by
  rintro y (stack|phys|pte|count)
  · exact .inl stack
  · right; right; right; right; right; right
    have inside := (hugePhysBounds lt).2.1
    have lo : (c6iMetalLayout.slotBase s).toNat + Kernel.Spec.PageTable.userWindowSize ≤ (hugePhys s i).toNat :=
      inside.2.1
    have hi : (hugePhys s i).toNat + Kernel.Spec.PageTable.hugePageSize ≤
        (c6iMetalLayout.slotBase s).toNat + c6iMetalLayout.slotSize s := inside.2.2
    unfold dataSpan area
    unfold area at phys
    omega
  · exact hugeUnmapAllowed s sp (i := i) (n := 1) lt y
      (.inr (.inr ⟨i,Nat.le_refl _,Nat.lt_succ_self i,pte⟩))
  · exact hugeUnmapAllowed s sp (i := i) (n := 1) lt y (.inr (.inl count))

theorem VmClock.hugeVmAllowed (s : Fin 16) (sp : Word) (hi : n ≤ Hybrid.hugePages s) :
    ∀ y, hugeVmMask s sp i n y → VmClock.allowed s sp y := by
  rintro y (stack|⟨j,_,lt,hit⟩)
  · exact .inl stack
  · exact hugeMapAllowed s sp (i := j) (by omega) y (.inr hit)

theorem VmClock.heapAllowed (data : HeapData r k root slot)
    (ok : ¬outsideBreak (M r k) slot (R r k 6)) (sp : Word) :
    ∀ y, heapMask slot sp (oldIndex r k slot) (newIndex r k) y → VmClock.allowed slot sp y := by
  have bound : (R r k 6).toNat ≤ 0x102000000 := Nat.le_of_not_gt (fun z => ok (.inl z))
  have hi := data.bounds.hi
  rintro y (pages|cell)
  · exact vmAllowed slot sp (by unfold oldIndex newIndex breakIndex; omega) y pages
  · exact .inr (.inr (.inl (by unfold breakCell area at *; omega)))

theorem sys_brk_confined (o : Ordinary r) (hw : ReloadReady r) (base : IsRoot root)
    (h : Here r k root 0x201090) (room : Room sp 120) (ptr : R r k 4 = sp)
    (top : Contains (M r k) sp ret) (low : ret.toNat < 2^32) (di : R r k 7 = proc slot)
    (data : ¬outsideBreak (M r k) slot (R r k 6) → HeapData r k root slot) :
    ∃ l, Preserved r k l slot ∧
      if outsideBreak (M r k) slot (R r k 6) then
        Returned r k l root ret sp (D r k (field slot 752) 64) (localStack sp)
      else BreakResult r k l root slot sp ret := by
  obtain ⟨l,run⟩ := sys_brk o hw base h room ptr top low di data
  refine ⟨l,?_,run⟩
  have hi := room.hi
  split at run
  · exact preserved (sp := sp) run.trail (fun _ e => .inl e) (by omega)
  · rename_i ok
    exact preserved run.returned.trail (heapAllowed (data ok) ok sp) (by omega)

theorem VmClock.MmapResult.frame (run : MmapResult r k l root slot sp ret) :
    ∃ v b, Returned r k l b ret sp v (VmClock.allowed slot sp) := by
  have widen {b v : Word} {A : Nat → Prop} (t : Returned r k l b ret sp v A)
      (sub : ∀ y, A y → VmClock.allowed slot sp y) :
      ∃ v b, Returned r k l b ret sp v (VmClock.allowed slot sp) :=
    ⟨v,b,⟨t.atEnd,t.trail.widen sub⟩,t.rsp,t.answer⟩
  unfold MmapResult at run
  dsimp only at run
  split at run
  · exact widen run (fun _ hit => .inl hit)
  split at run
  · split at run
    · rename_i ok
      have := (fixedBounds ok).2.2
      exact widen run.returned (vmAllowed slot sp (by omega))
    · exact widen run (fun _ hit => .inl hit)
  split at run
  · split at run
    · rename_i ok
      have nz : R r k 2 ≠ 0 := fun z => by
        have early : mmapEarly (R r k 2) (R r k 8) := .inl z
        contradiction
      exact widen run.returned (hugeVmAllowed slot sp (hugeRoundRange nz ok).2.2.1)
    · exact widen run (fun _ hit => .inl hit)
  · rcases run with ⟨_,i,t⟩|⟨_,⟨_,t⟩|⟨i,t⟩⟩
    · have := t.fit.hi
      exact widen t.returned (vmAllowed slot sp (by omega))
    · exact widen t (fun _ hit => .inl hit)
    · exact widen t.returned (hugeVmAllowed slot sp t.fit.hi)

theorem sys_mmap_confined (o : Ordinary r) (hw : ReloadReady r) (base : IsRoot root)
    (h : Here r k root 0x201190) (room : Room sp 168) (ptr : R r k 4 = sp)
    (top : Contains (M r k) sp ret) (low : ret.toNat < 2^32) (di : R r k 7 = proc slot)
    (data : ¬mmapEarly (R r k 2) (R r k 8) → MmapData r k root slot) :
    ∃ l, Preserved r k l slot ∧ MmapResult r k l root slot sp ret := by
  obtain ⟨l,run⟩ := sys_mmap o hw base h room ptr top low di data
  obtain ⟨_,_,t⟩ := run.frame
  have hi := room.hi
  exact ⟨l,preserved (sp := sp) t.trail (fun _ e => e) (by omega),run⟩

namespace VmClock

open Startup Startup.Window in
structure UserWritable (r : KernelRun) (k : Nat) (root : Word) (slot : Fin 16) (buf : Word) (n : Nat) : Prop where
  map : Direct.Mapped r k root
  words : Transfer.BulkRow slot (M r k)
  pages : ∃ live, Sparse (Transfer.homeOf slot) live (M r k) ∧ Span live buf.toNat n
  resident : Transfer.Resident (M r k) slot buf n

structure ClockData (r : KernelRun) (k : Nat) : Prop where
  boot : Backed (M r k) 0x629968 8
  nz : D r k 0x20d200 64 ≠ 0
  epoch : R r k 6 = 0 → Backed (M r k) 0x629970 8
  vmx : (stage r (k+13)).VMX_Operation_Mode = .Outside_VMX_Operation

def ClockReady (r : KernelRun) (k : Nat) (root : Word) (slot : Fin 16) :=
  (R r k 6).toNat ≤ 1 → ClockData r k ∧
    (Transfer.InvalidUserSpan (M r k) slot (R r k 2) 16 true ∨ UserWritable r k root slot (R r k 2) 16)

def randomLen (x : Word) := min x.toNat 4096

namespace Cha

abbrev U := BitVec 32

abbrev Image := Nat → U

def cellAt (b : Word) (i : Nat) := b + num (4*i)

def contents (r : KernelRun) (k : Nat) (b : Word) : Image := fun i => D r k (cellAt b i) 32

def Holds (r : KernelRun) (k : Nat) (b : Word) (n : Nat) (f : Image) :=
  ∀ i < n, contents r k b i = f i

def Buffer (r : KernelRun) (k : Nat) (b : Word) (n : Nat) :=
  ∀ i < n, Backed (M r k) (cellAt b i) 4

def keyBase : Word := 0x629940

def ctr : Word := 0x629960

end Cha

namespace Rng
open Cha

def atByte (dst : Word) (i : Nat) := dst + num i

structure State (r : KernelRun) (k : Nat) (key : Cha.Image) (c : Word) : Prop where
  buf : Buffer r k keyBase 8
  keys : Holds r k keyBase 8 key
  live : Backed (M r k) ctr 8
  count : D r k ctr 64 = c

def Ready (r : KernelRun) (k : Nat) (dst : Word) (n : Nat) (key : Cha.Image) (c : Word) :=
  State r k key c ∧ ∀ j < n, Backed (M r k) (atByte dst j) 1

abbrev hub : Word := 0x629980

abbrev len (r : KernelRun) (k : Nat) := randomLen (R r k 2)

def Access (r : KernelRun) (k : Nat) (root : Word) (s : Fin 16) (buf : Word) (n : Nat) :=
  0 < n → UserWritable r k root s buf n

abbrev initialKey (r : KernelRun) (k : Nat) := contents r k keyBase

abbrev initialCount (r : KernelRun) (k : Nat) := D r k ctr 64

def Rejected (r : KernelRun) (k : Nat) (s : Fin 16) :=
  0 < (R r k 2).toNat ∧ Transfer.InvalidUserSpan (M r k) s (R r k 6) (len r k) true

end Rng

def RandomReady (r : KernelRun) (k : Nat) (root : Word) (s : Fin 16) :=
  Rng.Rejected r k s ∨
    (Rng.Access r k root s (R r k 6) (Rng.len r k) ∧
     Rng.Ready r k Rng.hub (Rng.len r k) (Rng.initialKey r k) (Rng.initialCount r k))

end VmClock

inductive VmClock.Covered (r : KernelRun) (k : Nat) (root : Word) (slot : Fin 16) : Word → Prop where
  | brk (bad : outsideBreak (M r k) slot (R r k 6)) : Covered r k root slot 0x201090
  | brkInside (hw : ReloadReady r) (ok : ¬outsideBreak (M r k) slot (R r k 6))
      (data : HeapData r k root slot) :
      Covered r k root slot 0x201090
  | mmap (bad : mmapEarly (R r k 2) (R r k 8)) : Covered r k root slot 0x201190
  | mmapLate (hw : ReloadReady r) (data : MmapData r k root slot) : Covered r k root slot 0x201190
  | munmap (bad : unmapEarly (R r k 6) (R r k 2)) : Covered r k root slot 0x201340
  | munmapInvalid (row : HugeData slot (M r k)) (bad : ¬unmapValid (R r k 6) (R r k 2))
      (badHuge : ¬(hugeRange slot (R r k 6) (R r k 2) ∧ R r k 2 ≠ 0)) : Covered r k root slot 0x201340
  | munmapHuge (hw : ReloadReady r) (ok : hugeRange slot (R r k 6) (R r k 2)) (nz : R r k 2 ≠ 0)
      (data : HugeUnmapData r k slot (hugeIndex (R r k 6)) (hugeCount (R r k 2))) :
      Covered r k root slot 0x201340
  | munmapValid (hw : ReloadReady r) (ok : unmapValid (R r k 6) (R r k 2))
      (data : UnmapData r k slot (unmapIndex (R r k 6)) (unmapPages (R r k 2))) :
      Covered r k root slot 0x201340
  | arch (hw : FsHardware r) : Covered r k root slot 0x2013a0
  | clock (bad : 1 < (R r k 6).toNat) : Covered r k root slot 0x206da0
  | time (ready : ClockReady r k root slot) : Covered r k root slot 0x206da0
  | random (nz : 0 < (R r k 2).toNat)
      (bad : Transfer.InvalidUserSpan (M r k) slot (R r k 6) (randomLen (R r k 2)) true) :
      Covered r k root slot 0x206bc0
  | getrandom (space : Room (R r k 4) 344) (ready : RandomReady r k root slot) :
      Covered r k root slot 0x206bc0

theorem user_map_page_confined (o : Ordinary r) (h : Here r k root 0x2053e0)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Room sp 56)
    (low : ret.toNat < 2^32) (di : R r k 7 = proc slot)
    (data : accepts (R r k 6) → MapData r k root slot (unmapIndex (R r k 6))) :
    let i := unmapIndex (R r k 6)
    ∃ l, Preserved r k l slot ∧
      if accepts (R r k 6) then
        Returned r k l root ret sp 0 (mapMask slot i sp) ∧ mapEffect r k l slot i sp ∧
        ∀ j, callee j → j ≠ 4 → R r l j = R r k j
      else Returned r k l root ret sp invalid noWrite := by
  obtain ⟨l,run⟩ := user_map_page o h ptr top room low di data
  refine ⟨l,?_,run⟩
  have hi := room.hi
  split at run
  · rename_i ok
    exact preserved run.1.trail (mapAllowed slot sp (data ok).lt) (by omega)
  · exact preserved (sp := sp) run.trail (fun _ e => False.elim e) (by omega)

theorem user_unmap_range_confined (o : Ordinary r) (hw : ReloadReady r) (base : IsRoot root)
    (h : Here r k root 0x205520) (ptr : R r k 4 = sp) (room : Room sp 16)
    (top : Contains (M r k) sp ret) (low : ret.toNat < 2^32)
    (di : R r k 7 = proc slot) (si : R r k 6 = vaAt i) (dx : R r k 2 = num (4096*n))
    (data : UnmapData r k slot i n) :
    ∃ l, Preserved r k l slot ∧ Walk r k l (afterRoot (M r k) slot root) ret (unmapMask slot i n sp) ∧
      R r l 4 = sp + 8 ∧ R r l 3 = R r k 3 ∧ R r l 5 = R r k 5 ∧
      UnmapResult r k l slot i n ∧
      (∀ j : BitVec 5, 12 ≤ j.toNat → R r l j = R r k j) ∧
      (activeSlot (M r k) slot → ∃ j, k ≤ j ∧ j + 2 = l ∧ Here r j root 0x2074ec ∧
        R r j 7 = c6iMetalLayout.slotPml4 slot) := by
  obtain ⟨l,run⟩ := user_unmap_range o hw base h ptr room top low di si dx data
  have hi := room.hi
  exact ⟨l,preserved run.1.trail (unmapAllowed slot sp data.bd) (by omega),run⟩

theorem user_map_huge_page_confined (o : Ordinary r) (h : Here r k root 0x207930)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Room sp 72)
    (low : ret.toNat < 2^32) (di : R r k 7 = proc slot)
    (si : R r k 6 = hugeVaAt i) (data : HugeMapData r k root slot i) :
    ∃ l, Preserved r k l slot ∧ Returned r k l root ret sp 0 (hugeMapMask slot i sp) ∧ hugeMapEffect r k l slot i sp ∧
      ∀ j, callee j → j ≠ 4 → R r l j = R r k j := by
  obtain ⟨l,run⟩ := user_map_huge_page_valid o h ptr top room low di si data
  have hi := room.hi
  exact ⟨l,preserved run.1.trail (hugeMapAllowed slot sp data.lt) (by omega),run⟩

theorem user_unmap_huge_range_confined (o : Ordinary r) (hw : ReloadReady r) (base : IsRoot root)
    (h : Here r k root 0x207a70) (ptr : R r k 4 = sp) (room : Room sp 8)
    (top : Contains (M r k) sp ret) (low : ret.toNat < 2^32)
    (di : R r k 7 = proc slot) (si : R r k 6 = hugeVaAt i) (dx : R r k 2 = num (0x200000*n))
    (data : HugeUnmapData r k slot i n) :
    ∃ l, Preserved r k l slot ∧ Walk r k l (afterRoot (M r k) slot root) ret (hugeUnmapMask slot i n sp) ∧
      R r l 4 = sp + 8 ∧ R r l 3 = R r k 3 ∧ R r l 5 = R r k 5 ∧
      HugeUnmapResult r k l slot i n ∧
      (∀ j : BitVec 5, 12 ≤ j.toNat → R r l j = R r k j) ∧
      (activeSlot (M r k) slot → ∃ j, k ≤ j ∧ j + 2 = l ∧ Here r j root 0x2074ec ∧
        R r j 7 = c6iMetalLayout.slotPml4 slot) := by
  obtain ⟨l,run⟩ := user_unmap_huge_range o hw base h ptr room top low di si dx data
  have hi := room.hi
  exact ⟨l,preserved run.1.trail (hugeUnmapAllowed slot sp data.bd) (by omega),run⟩

end JobChannel.HTTPS.Agent.Low
