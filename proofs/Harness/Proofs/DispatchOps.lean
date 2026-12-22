import Harness.Proofs.CopyFlow
import Harness.Proofs.HybridRows
import Harness.Proofs.PipeOpenFileEntry
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple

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

open X86Proofs.VM Loop
namespace Dispatch
open Transfer
open Pipes (Over Static Above Area Region Window Frames Waits Idle Stationary)
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
variable {l u : Nat} {mem mem' : Ram} {sp ret : Word} {P : Word → Prop} {slot : Fin 16}

def tfBase (slot : Fin 16) : Word := Roles.procAddr slot + 0x200

def tfWord (slot : Fin 16) (i : Nat) : Word := tfBase slot + num (8 * i)

def stateAddr (slot : Fin 16) : Word := Roles.procAddr slot + 0x2b0

def curSlotAddr : Word := 0x20d1f0

def ProcWrite (slot : Fin 16) (x : Word) : Prop :=
  (tfBase slot).toNat ≤ x.toNat ∧ x.toNat < (tfBase slot).toNat + 180

def TfWrite (slot : Fin 16) (x : Word) : Prop :=
  (tfBase slot).toNat ≤ x.toNat ∧ x.toNat < (tfBase slot).toNat + 176

theorem TfWrite.toProc (h : TfWrite slot x) : ProcWrite slot x :=
  ⟨h.1, by unfold TfWrite at h; omega⟩

def TfMask (sp : Word) (slot : Fin 16) (x : Word) : Prop :=
  StackPart sp x ∨ TfWrite slot x

theorem procAddr_val (slot : Fin 16) :
    (Roles.procAddr slot).toNat = 0x20d210 + slot.val * 0x390 := by
  revert slot
  decide

theorem tfBase_val (slot : Fin 16) :
    (tfBase slot).toNat = 0x20d410 + slot.val * 0x390 := by
  revert slot
  decide

theorem stateAddr_val (slot : Fin 16) :
    (stateAddr slot).toNat = 0x20d4c0 + slot.val * 0x390 := by
  revert slot
  decide

theorem tfWord_val (slot : Fin 16) (hi : i < 22) :
    (tfWord slot i).toNat = (tfBase slot).toNat + 8 * i := by
  have hb := tfBase_val slot
  have hslot := slot.isLt
  unfold tfWord num
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem ProcWrite.bounds (h : ProcWrite slot x) :
    0x20d410 ≤ x.toNat ∧ x.toNat < 0x210bc0 := by
  have hb := tfBase_val slot
  have hslot := slot.isLt
  unfold ProcWrite at h
  omega

theorem ProcWrite.offLayout (h : ProcWrite slot x) : ¬ x.toNat < 0x20d210 := by
  have := h.bounds; omega

theorem ProcWrite.offPipes (h : ProcWrite slot x) (d : Harness.Pipe) :
    ¬ ((Pipes.base d).toNat ≤ x.toNat ∧ x.toNat < (Pipes.base d).toNat + 4120) := by
  have hb := h.bounds
  have hp : 0x212960 ≤ (Pipes.base d).toNat := by cases d <;> decide
  omega

theorem ProcWrite.offScratch (h : ProcWrite slot x) :
    ¬ (0x629980 ≤ x.toNat ∧ x.toNat < 0x629980 + Harness.chunkMax) := by
  have := h.bounds; omega

theorem ProcWrite.offRegion (h : ProcWrite slot x) (d : Harness.Pipe) :
    ¬ Region d x := by
  rintro (hr | hs)
  · exact h.offPipes d ⟨by omega, hr.2⟩
  · exact h.offScratch hs

theorem ProcWrite.offOpenFile (h : ProcWrite slot x) (d : Harness.Pipe) (wr : Bool) :
    ¬ ((Pipes.openAt d wr).toNat ≤ x.toNat ∧ x.toNat < (Pipes.openAt d wr).toNat + 24) := by
  have hb := h.bounds
  have ho : 0x211d60 ≤ (Pipes.openAt d wr).toNat := by cases d <;> cases wr <;> decide
  omega

theorem ProcWrite.offDescriptor (h : ProcWrite slot x) (d : Harness.Pipe) (wr : Bool) :
    ¬ ((Pipes.descriptorAt d wr).toNat ≤ x.toNat ∧ x.toNat < (Pipes.descriptorAt d wr).toNat + 4) := by
  have hCheck : ∀ (s : Fin 16) (p : Harness.Pipe) (w : Bool),
      (Pipes.descriptorAt p w).toNat + 4 ≤ (tfBase s).toNat ∨
      (tfBase s).toNat + 180 ≤ (Pipes.descriptorAt p w).toNat := by
    intro s p w
    cases p <;> cases w <;> revert s <;> decide
  rcases hCheck slot d wr with h1 | h2 <;> (unfold ProcWrite at h; omega)

theorem ProcWrite.offStack (h : ProcWrite slot x) : ¬ 0x1200000 ≤ x.toNat := by
  have := h.bounds; omega

theorem ProcWrite.offRemote (h : ProcWrite slot x) : ¬ remoteByte x := by
  have := h.bounds
  unfold remoteByte
  omega

def DispatchMask (sp : Word) (slot : Fin 16) (x : Word) : Prop :=
  StackPart sp x ∨ ProcWrite slot x

theorem TfMask.toDispatch (h : TfMask sp slot x) : DispatchMask sp slot x :=
  h.imp_right TfWrite.toProc

theorem flowHeld (h : Flow r k l (DispatchMask sp slot)) (top : sp.toNat ≤ 0x1600000) :
    Held r k l := by
  refine ⟨?_, h.fixed⟩
  intro x hx
  refine h.frame x (.inr hx) ?_
  rintro (hs | hp)
  · have := hs.2; unfold remoteByte at hx; omega
  · exact hp.offRemote hx

theorem flowBulkRow {who : Fin 16} (h : Flow r k l (DispatchMask sp slot))
    (row : BulkRow who (r.state k).cpu.external) :
    BulkRow who (r.state l).cpu.external := by
  have keep (x : Word) (hx : x.toNat < 0x20d210) :
      (r.state l).cpu.external[x]? = (r.state k).cpu.external[x]? := by
    refine h.frame x (.inl (by omega)) ?_
    rintro (hs | hp)
    · have := hs.1; omega
    · exact hp.offLayout hx
  have bd1 := (by decide : ∀ j : Fin 16, ((num j.val <<< 3) + 0x20d020).toNat + 8 ≤ 0x20d210) who
  have bd2 := (by decide : ∀ j : Fin 16, ((num j.val <<< 3) + 0x20d120).toNat + 8 ≤ 0x20d210) who
  have bd3 := (by decide : ∀ j : Fin 16, ((num j.val <<< 3) + 0x20d0a0).toNat + 8 ≤ 0x20d210) who
  have keepBacked {a : Word} (rd : Backed (r.state k).cpu.external a 8) (top : a.toNat + 8 ≤ 0x20d210) :
      Backed (r.state l).cpu.external a 8 :=
    ⟨rd.lo, rd.hi, fun j hj => by rw [keep _ (by rw [rd.addr hj]; omega)]; exact rd.live j hj⟩
  refine ⟨⟨?_, ?_, keepBacked row.baseRead bd1, keepBacked row.pml4Read bd2⟩,
    ?_, keepBacked row.sizeRead bd3⟩
  · exact (memLoad_congr fun i hi => by
      simp only [memByte, PhysicalMemory.read]
      rw [keep _ (by rw [Pipes.small_add (by omega)]; omega)]).trans row.slotBase
  · exact (memLoad_congr fun i hi => by
      simp only [memByte, PhysicalMemory.read]
      rw [keep _ (by rw [Pipes.small_add (by omega)]; omega)]).trans row.slotPml4
  · exact (memLoad_congr fun i hi => by
      simp only [memByte, PhysicalMemory.read]
      rw [keep _ (by rw [Pipes.small_add (by omega)]; omega)]).trans row.slotSize

theorem flowArea {d : Harness.Pipe} (h : Flow r k l (DispatchMask sp slot))
    (area : Area (r.state k).cpu.external d) : Area (r.state l).cpu.external d := by
  intro x hx
  have eq : (r.state l).cpu.external[x]? = (r.state k).cpu.external[x]? := by
    refine h.frame x (.inl hx.bounds.2) ?_
    rintro (hs | hp)
    · have := hs.1
      unfold Region Harness.chunkMax at hx
      have := Pipes.baseLow d
      omega
    · exact hp.offRegion d hx
  rw [eq]
  exact area x hx

theorem flowMapped {d : Harness.Pipe} {wr : Bool}
    (h : Flow r k l (DispatchMask sp slot))
    (wire : Mapped (r.state k).cpu.external d wr) :
    Mapped (r.state l).cpu.external d wr := by
  have keepDesc (i : Nat) (hi : i < 4) :
      (r.state l).cpu.external[Pipes.descriptorAt d wr + BitVec.ofNat 64 i]? =
      (r.state k).cpu.external[Pipes.descriptorAt d wr + BitVec.ofNat 64 i]? := by
    have bd := Pipes.descriptor_bound d wr
    have addr := Pipes.small_add (a := Pipes.descriptorAt d wr) (i := i) (by omega)
    refine h.frame _ (.inl (by omega)) ?_
    rintro (hs | hp)
    · have := hs.1; omega
    · exact hp.offDescriptor d wr ⟨by omega, by omega⟩
  have openTop : (Pipes.openAt d wr).toNat + 24 ≤ 0x220000 := by
    cases d <;> cases wr <;> decide
  have keepFile (i : Nat) (hi : i < 24) :
      (r.state l).cpu.external[Pipes.openAt d wr + BitVec.ofNat 64 i]? =
      (r.state k).cpu.external[Pipes.openAt d wr + BitVec.ofNat 64 i]? := by
    have addr := Pipes.small_add (a := Pipes.openAt d wr) (i := i) (by omega)
    refine h.frame _ (.inl (by omega)) ?_
    rintro (hs | hp)
    · have := hs.1; omega
    · exact hp.offOpenFile d wr ⟨by omega, by omega⟩
  have keepPeer (i : Nat) (hi : i < 4) :
      (r.state l).cpu.external[(Pipes.base d + (if wr then 4 else 8)) + BitVec.ofNat 64 i]? =
      (r.state k).cpu.external[(Pipes.base d + (if wr then 4 else 8)) + BitVec.ofNat 64 i]? := by
    have hp : (Pipes.base d).toNat ≤ (Pipes.base d + (if wr then 4 else 8)).toNat ∧
        (Pipes.base d + (if wr then 4 else 8)).toNat + 4 ≤ (Pipes.base d).toNat + 4120 ∧
        (Pipes.base d + (if wr then 4 else 8)).toNat + 4 ≤ 0x220000 := by
      cases d <;> cases wr <;> decide
    have addr := Pipes.small_add (a := Pipes.base d + (if wr then 4 else 8)) (i := i) (by omega)
    refine h.frame _ (.inl (by omega)) ?_
    rintro (hs | hp')
    · have := hs.1; omega
    · exact hp'.offPipes d ⟨by omega, by omega⟩
  have openEq (off : Nat) (ho : off + 4 ≤ 24) :
      ramReadU32 (r.state l).cpu.external (Pipes.openAt d wr + BitVec.ofNat 64 off) =
      ramReadU32 (r.state k).cpu.external (Pipes.openAt d wr + BitVec.ofNat 64 off) := by
    apply Pipes.word_congr
    intro j hj
    have hadd : Pipes.openAt d wr + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
        Pipes.openAt d wr + BitVec.ofNat 64 (off + j) := by
      rw [BitVec.add_assoc, ←BitVec.ofNat_add]
    rw [hadd]
    exact congrArg (fun o : Option UInt8 => o.getD 0) (keepFile (off + j) (by omega))
  have hKind : ramReadU32 (r.state l).cpu.external (Pipes.openAt d wr + 4) =
      ramReadU32 (r.state k).cpu.external (Pipes.openAt d wr + 4) := openEq 4 (by decide)
  have hLink : ramReadU32 (r.state l).cpu.external (Pipes.openAt d wr + 8) =
      ramReadU32 (r.state k).cpu.external (Pipes.openAt d wr + 8) := openEq 8 (by decide)
  have hDesc : ramReadU32 (r.state l).cpu.external (Pipes.descriptorAt d wr) =
      ramReadU32 (r.state k).cpu.external (Pipes.descriptorAt d wr) :=
    Pipes.word_congr fun j hj => congrArg (fun o : Option UInt8 => o.getD 0) (keepDesc j hj)
  refine ⟨⟨by rw [hDesc]; exact wire.toRouted.number, by rw [hKind]; exact wire.toRouted.kind,
      by rw [hLink]; exact wire.toRouted.channel⟩,
    ⟨wire.slot.lo, wire.slot.hi, fun j hj => by rw [keepDesc j (by omega)]; exact wire.slot.live j hj⟩,
    ⟨wire.kindBytes.lo, wire.kindBytes.hi, fun j hj => by
      have hadd : Pipes.openAt d wr + 4 + BitVec.ofNat 64 j = Pipes.openAt d wr + BitVec.ofNat 64 (4 + j) := by
        rw [BitVec.add_assoc]; exact congrArg (Pipes.openAt d wr + ·) (BitVec.ofNat_add 4 j).symm
      rw [hadd, keepFile (4 + j) (by omega), ←hadd]; exact wire.kindBytes.live j hj⟩,
    ⟨wire.linkBytes.lo, wire.linkBytes.hi, fun j hj => by
      have hadd : Pipes.openAt d wr + 8 + BitVec.ofNat 64 j = Pipes.openAt d wr + BitVec.ofNat 64 (8 + j) := by
        rw [BitVec.add_assoc]; exact congrArg (Pipes.openAt d wr + ·) (BitVec.ofNat_add 8 j).symm
      rw [hadd, keepFile (8 + j) (by omega), ←hadd]; exact wire.linkBytes.live j hj⟩,
    ⟨wire.peer.lo, wire.peer.hi, fun j hj => by rw [keepPeer j hj]; exact wire.peer.live j hj⟩⟩

theorem flowWaits (h : Flow r (k+n) (k+l) (DispatchMask sp slot))
    (ok : Frames r k n) : Waits r k n l := by
  have le : n ≤ l := Nat.le_of_add_le_add_left h.order
  have walk (i : Nat) (lo : n ≤ i) (hi : i ≤ l) : Waits r k n i := by
    induction lo with
    | refl => exact .refl ok
    | @step j lj ih =>
      have prev := ih (by omega)
      have stay : ∀ d : Harness.Pipe, Stationary r (k+j) d := by
        intro d
        have bd := Pipes.baseLow d
        have hPipe (x : Word) (hx : (Pipes.base d).toNat ≤ x.toNat ∧ x.toNat < (Pipes.base d).toNat + 4120) :
            (r.state (k+j+1)).cpu.external[x]? = (r.state (k+j)).cpu.external[x]? := by
          have hjlo : n ≤ j := lj
          refine h.tick (k+j) (by omega) (by omega) x (by omega) ?_
          rintro (hs | hp)
          · have := hs.1; omega
          · exact hp.offPipes d hx
        have hWord (off : Nat) (ho : off + 4 ≤ 4120) :
            ramReadU32 (r.state (k+j+1)).cpu.external (Pipes.base d + BitVec.ofNat 64 off) =
            ramReadU32 (r.state (k+j)).cpu.external (Pipes.base d + BitVec.ofNat 64 off) := by
          apply Pipes.word_congr
          intro b hb
          have hadd : Pipes.base d + BitVec.ofNat 64 off + BitVec.ofNat 64 b =
              Pipes.base d + BitVec.ofNat 64 (off + b) := by
            rw [BitVec.add_assoc, ←BitVec.ofNat_add]
          rw [hadd]
          have addr := Pipes.small_add (a := Pipes.base d) (i := off + b) (by omega)
          exact congrArg (fun o : Option UInt8 => o.getD 0) (hPipe _ ⟨by omega, by omega⟩)
        refine ⟨?_, ?_, ?_⟩
        · have h0 := hWord 0 (by decide)
          have hzero : Pipes.base d + BitVec.ofNat 64 0 = Pipes.base d := BitVec.add_zero _
          rw [hzero] at h0
          exact congrArg (fun w : UInt32 => w == 1) h0
        · exact congrArg UInt32.toNat (hWord 16 (by decide))
        · intro idx hidx
          have addr := Pipes.cellVal d hidx
          unfold Harness.chunkMax at hidx
          exact congrArg (fun o : Option UInt8 => o.getD 0) (hPipe (Pipes.cell d idx) ⟨by omega, by omega⟩)
      have hjlo : n ≤ j := lj
      exact prev.add (.of_all prev.frames stay) (h.quiet (k+j) (by omega) (by omega))
  exact walk l le (Nat.le_refl _)

theorem flowWindow {d : Harness.Pipe}
    (h : Flow r (k+n) (k+l) (DispatchMask sp slot)) (w : Window r k n d) :
    Window r k l d := by
  have wait := flowWaits h w.frames
  have bd := Pipes.baseLow d
  have hHead : (Pipes.slot r k l d).buffer.head = (Pipes.slot r k n d).buffer.head := by
    apply congrArg UInt32.toNat
    apply Pipes.word_congr
    intro b hb
    have hadd : Pipes.base d + 12 + BitVec.ofNat 64 b = Pipes.base d + BitVec.ofNat 64 (12 + b) := by
      rw [BitVec.add_assoc]; exact congrArg (Pipes.base d + ·) (BitVec.ofNat_add 12 b).symm
    rw [hadd]
    have addr := Pipes.small_add (a := Pipes.base d) (i := 12 + b) (by omega)
    refine congrArg (fun o : Option UInt8 => o.getD 0) (h.frame _ (.inl (by omega)) ?_)
    rintro (hs | hp)
    · have := hs.1; omega
    · exact hp.offPipes d ⟨by omega, by omega⟩
  exact ⟨wait.frames, wait.live w.live, w.sync.move wait hHead, flowArea h w.area⟩

theorem lowStoreFlow {cpu : Cpu} {n : Nat} {v : BitVec n} (o : Ordinary r) (covered : r.Covered k)
    (h : @Store (binding r k) root (stage r k) cpu q p n v)
    (hi : p.toNat + n / 8 ≤ 0x1200000)
    (mask : ∀ j < n / 8, P (p + BitVec.ofNat 64 j)) :
    Reached r (k+1) root q ∧
    (∀ j, reg (stage r (k+1)) j = reg (stage r k) j) ∧
    Flow r k (k+1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k+1)).cpu.external[x]? = (memStore (r.state k).cpu.external p v)[x]?) := by
  letI := binding r k
  have eff : EffectAt r k root cpu q p v := h.toWriteEdge
  have step : quietResult r k cpu := eff.processor o.booted
  have after := Pipes.afterStore o.booted covered eff
  have noIss := eff.noIssue o.booted (by omega)
  have held := eff.held o covered (by omega)
  have keepOff (x : Word) (hx : Protected x) (noP : ¬ P x) :
      (r.state (k+1)).cpu.external[x]? = (r.state k).cpu.external[x]? := by
    rcases hx with low | high
    · rw [after x low]
      refine memStore_getElem?_of_ne _ _ _ _ ?_
      intro j hj eq
      exact noP (eq ▸ mask j hj)
    · exact held.ram x high
  refine ⟨step.atNext o h.ready h.pc covered, fun j => (step.next o ▸ h.regs j),
    ⟨by omega, fun j jlo jhi => by rw [show j = k by omega]; exact noIss, held.fixed,
      fun j jlo jhi x xlo noP => by rw [show j = k by omega]; exact keepOff x (.inl (by omega)) noP,
      keepOff, ?_⟩, after⟩
  intro x hx hlive
  rcases hx with low | high
  · rw [after x low]; exact memStore_isSome _ _ _ _ hlive
  · rw [held.ram x high]; exact hlive

theorem nop10Step (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]) :
    Retained r k root (p + 10) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := .sib 0 (some 0) 0 (.d32 0)
  have hbytes : encodeNopM [0x66, 0x2e] am = [0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] := by
    decide
  have hlen : nopMemLen [0x66, 0x2e] am = 10 := by decide
  obtain ⟨t, step, e⟩ := plain h (p + 10)
    (nop_m_effect_step p [0x66, 0x2e] (by decide) (by decide) am (by decide) (by decide) (by decide))
    (nop_m_effect_exact p [0x66, 0x2e] (by decide) (by decide) am (by decide) (by decide) (by decide))
    h.pc (hbytes ▸ part) (by rw [hlen]; rfl) rfl
  exact Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl)

theorem load64Step (o : Ordinary r) (h : Reached r k root p)
    (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (dst : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB)
    (part : Slice p (rex :: 0x8b :: am.modrm dst :: am.tail))
    (eq : am.addr (stage r k) (p + num (3 + am.tail.length)) = a)
    (rd : Backed (r.state k).cpu.external a 8) :
    Changed r k root (p + num (3 + am.tail.length))
      (gprNumber 0 (rexR rex.toBitVec) dst) (memLoad (r.state k).cpu.external a 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [←eq] at rd ⊢
  have b := rd.busData
  obtain ⟨t, step, e⟩ := plain h (p + num (3 + am.tail.length))
    (mov_r64_m64_effect_step_data p rex hrex dst am hv hx hb)
    (mov_r64_m64_effect_exact_data p rex hrex dst am hv hx hb)
    ⟨h.pc, b.limit, b⟩ part rfl rfl
  have hval : reg t (gprNumber 0 (rexR rex.toBitVec) dst) =
      memLoad (r.state k).cpu.external (am.addr (stage r k) (p + num (3 + am.tail.length))) 64 := by
    have w : reg t (gprNumber 0 (rexR rex.toBitVec) dst) =
        memLoad (stage r k).external (am.addr (stage r k) (p + num (3 + am.tail.length))) 64 := e.writes
    rw [w, Backed.load (n := 64) b, stage_ram]
  refine Fetched.change step o hval ?_
  intro j ne
  exact e.agrees.agree (.reg j)
    (by change _ ∉ [Component.reg (gprNumber 0 (rexR rex.toBitVec) dst), .rip]; simp; exact ne) rfl

theorem store64Step (o : Ordinary r) (h : Reached r k root p)
    (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (src : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB)
    (part : Slice p (rex :: 0x89 :: am.modrm src :: am.tail))
    (eq : am.addr (stage r k) (p + num (3 + am.tail.length)) = a)
    (wr : Writable (r.state k).cpu.external a 8)
    (hi : a.toNat + 8 ≤ 0x1200000)
    (mask : ∀ j < 8, P (a + BitVec.ofNat 64 j)) :
    Reached r (k+1) root (p + num (3 + am.tail.length)) ∧
    (∀ j, reg (stage r (k+1)) j = reg (stage r k) j) ∧
    Flow r k (k+1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k+1)).cpu.external[x]? =
        (memStore (r.state k).cpu.external a (reg (stage r k) (gprNumber 0 (rexR rex.toBitVec) src)))[x]?) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let wr' : Writable (stage r k).external.ram a 8 := by rw [stage_ram]; exact wr
  rw [←eq] at wr'
  obtain ⟨t, st⟩ := store h (p + num (3 + am.tail.length))
    (reg (stage r k) (gprNumber 0 (rexR rex.toBitVec) src)) wr'
    (mov_m64_r64_effect_step_data p rex hrex src am hv hx hb)
    (mov_m64_r64_effect_exact_data p rex hrex src am hv hx hb)
    ⟨h.pc, wr'.valid root⟩ part (Lift.applyWrites_mem_external _ _ _) rfl
    (by intro j; simp [movM64R64Effect])
  rw [eq] at st
  exact lowStoreFlow o h.covered st hi mask

theorem store32ImmStep (o : Ordinary r) (h : Reached r k root p)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0)
    (imm : BitVec 32)
    (part : Slice p (0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm)))
    (eq : am.addr (stage r k) (p + num (6 + am.tail.length)) = a)
    (wr : Writable (r.state k).cpu.external a 4)
    (hi : a.toNat + 4 ≤ 0x1200000)
    (mask : ∀ j < 4, P (a + BitVec.ofNat 64 j)) :
    Reached r (k+1) root (p + num (6 + am.tail.length)) ∧
    (∀ j, reg (stage r (k+1)) j = reg (stage r k) j) ∧
    Flow r k (k+1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k+1)).cpu.external[x]? = (memStore (r.state k).cpu.external a imm)[x]?) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let wr' : Writable (stage r k).external.ram a 4 := by rw [stage_ram]; exact wr
  rw [←eq] at wr'
  obtain ⟨t, st⟩ := store h (p + num (6 + am.tail.length)) imm wr'
    (mov_m32_imm32_effect_step_data p am hv hx hb imm)
    (mov_m32_imm32_effect_exact_data p am hv hx hb imm)
    ⟨h.pc, wr'.valid root⟩ part (Lift.applyWrites_mem_external _ _ _) rfl
    (by intro j; simp [movM32Imm32Effect])
  rw [eq] at st
  exact lowStoreFlow o h.covered st hi mask

theorem cmp64Imm8Step (o : Ordinary r) (h : Reached r k root p)
    (rex modrm : UInt8) (imm : BitVec 8)
    (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 7)
    (part : Slice p (rex :: 0x83 :: modrm :: immBytes 8 imm)) :
    Retained r k root (p + 4) ∧
    flags (stage r (k+1)) =
      cmpSpec (reg (stage r k) (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))) (imm.signExtend 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t, step, e⟩ := plain h (p + 4)
    (cmp_r64_imm8_effect_step p rex modrm imm hrex hmod hreg)
    (cmp_r64_imm8_effect_exact p rex modrm imm hrex hmod hreg)
    h.pc part rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl), ?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem load32LowStep (o : Ordinary r) (h : Reached r k root p) (dst : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0)
    (part : Slice p (0x8B :: am.modrm dst :: am.tail))
    (eq : am.addr (stage r k) (p + num (2 + am.tail.length)) = a)
    (rd : Backed (r.state k).cpu.external a 4) :
    Changed r k root (p + num (2 + am.tail.length))
      (gprNumber 0 0 dst) (num (ramReadU32 (r.state k).cpu.external a).toNat) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [←eq] at rd ⊢
  have b := rd.busData
  obtain ⟨t, step, e⟩ := plain h (p + num (2 + am.tail.length))
    (mov_r32_m32_low_effect_step_data p dst am hv hx hb)
    (mov_r32_m32_low_effect_exact_data p dst am hv hx hb)
    ⟨h.pc, b.limit, b⟩ part rfl rfl
  refine Fetched.change step o (e.writes.trans (wordNum b)) ?_
  intro j ne
  exact e.agrees.agree (.reg j)
    (by change _ ∉ [Component.reg (gprNumber 0 0 dst), .rip]; simp; exact ne) rfl

theorem mov64Imm64Step (o : Ordinary r) (h : Reached r k root p)
    (rex op : UInt8) (hrex : RexWPrefix rex.toBitVec) (hop : MovImmOpcode op) (imm : BitVec 64)
    (part : Slice p (rex :: op :: immBytes 64 imm)) :
    Changed r k root (p + 10) (gprNumber 0 (rexB rex.toBitVec) (opcodeReg op)) imm := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t, step, e⟩ := plain h (p + 10)
    (mov_r64_imm64_effect_step p rex op hrex hop imm)
    (mov_r64_imm64_effect_exact p rex op hrex hop imm)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j)
    (by change _ ∉ [Component.reg (gprNumber 0 (rexB rex.toBitVec) (opcodeReg op)), .rip]; simp; exact ne) rfl

theorem cmpMem32Step (o : Ordinary r) (h : Reached r k root p)
    (rex : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
    (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 8)
    (part : Slice p (rex :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm)))
    (eq : am.addr (stage r k) (p + num (4 + am.tail.length)) = a)
    (rd : Backed (r.state k).cpu.external a 4) :
    Retained r k root (p + num (4 + am.tail.length)) ∧
    flags (stage r (k+1)) =
      cmpSpec (memLoad (r.state k).cpu.external a 32) (imm.signExtend 32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [←eq] at rd ⊢
  have b := rd.busData
  obtain ⟨t, step, e⟩ := plain h (p + num (4 + am.tail.length))
    (cmp_m32_imm8_rex_effect_step_data p rex hrex am hv hx hb imm)
    (cmp_m32_imm8_rex_effect_exact_data p rex hrex am hv hx hb imm)
    ⟨h.pc, b.limit, b⟩ part rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl), ?_⟩
  rw [(Fetched.result step o).next o]
  have z : flags t = cmpSpec (memLoad (stage r k).external
      (am.addr (stage r k) (p + num (4 + am.tail.length))) 32) (imm.signExtend 32) := exactFlags e.flags
  change flags t = _
  rw [z, Backed.load (n := 32) b, stage_ram]

theorem cmpMem64Step (o : Ordinary r) (h : Reached r k root p)
    (rex : UInt8) (hrex : RexWPrefix rex.toBitVec)
    (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 8)
    (part : Slice p (rex :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm)))
    (eq : am.addr (stage r k) (p + num (4 + am.tail.length)) = a)
    (rd : Backed (r.state k).cpu.external a 8) :
    Retained r k root (p + num (4 + am.tail.length)) ∧
    flags (stage r (k+1)) =
      cmpSpec (memLoad (r.state k).cpu.external a 64) (imm.signExtend 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [←eq] at rd ⊢
  have b := rd.busData
  obtain ⟨t, step, e⟩ := plain h (p + num (4 + am.tail.length))
    (cmp_m64_imm8_effect_step_data p rex hrex am hv hx hb imm)
    (cmp_m64_imm8_effect_exact_data p rex hrex am hv hx hb imm)
    ⟨h.pc, b.limit, b⟩ part rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl), ?_⟩
  rw [(Fetched.result step o).next o]
  have z : flags t = cmpSpec (memLoad (stage r k).external
      (am.addr (stage r k) (p + num (4 + am.tail.length))) 64) (imm.signExtend 64) := exactFlags e.flags
  change flags t = _
  rw [z, Backed.load (n := 64) b, stage_ram]

end Dispatch
end JobChannel.HTTPS.Agent.Low
