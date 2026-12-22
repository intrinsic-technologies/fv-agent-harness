import Harness.Proofs.DispatchPipe
import Harness.Proofs.ExchangeFrame

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

namespace Exchange
open Startup Startup.Window Transfer Dispatch Trap Sched
open _root_.JobChannel.Harness (chunkMax)
open Pipes (Window Frames Waits Single HoldsBytes actor fd baseLow sampleAt sent taken)
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low (used)
abbrev PipeMapped := _root_.JobChannel.HTTPS.Agent.Low.Mapped
variable {l u : Nat} {sp ret tfPtr buf asked : Word} {d : Harness.Pipe} {live : Present}

def HighBank (r : KernelRun) (k : Nat) : Prop :=
  ∀ b, IsRoot b → Direct.HighTables (TableBytes c6iMetalLayout) b (M r k)

theorem HighBank.ofAgree (h : HighBank r k)
    (eq : ∀ x, TableBytes c6iMetalLayout x → (M r l)[x]? = (M r k)[x]?) : HighBank r l :=
  fun b hb => (h b hb).of_agree eq

theorem HighBank.flow {P : Word → Prop} (h : HighBank r k) (fl : Flow r k l P)
    (sep : ∀ x, TableBytes c6iMetalLayout x → ¬ P x) : HighBank r l :=
  h.ofAgree fun x hx => fl.frame x (.inr (.inl hx)) (sep x hx)

theorem HighBank.trail {A : Nat → Prop} (h : HighBank r k) (tr : Trail r k l A)
    (sep : ∀ x, TableBytes c6iMetalLayout x → ¬ A x.toNat) : HighBank r l :=
  h.ofAgree fun x hx => tr.byte x (.inr (.inl hx)) (sep x hx)

theorem HighBank.userLanded {P : Word → Prop} (h : HighBank r k)
    (u : UserLanded r k l root P) (sep : ∀ x, TableBytes c6iMetalLayout x → ¬ P x) : HighBank r l :=
  h.ofAgree fun x hx => u.frame x (.inr (.inl hx)) (sep x hx)

theorem mappedOfCtrl {root1 root2 : Word} (h : Direct.Mapped r k root1)
    (sc : SameControls (stage r k) (stage r l))
    (hb : HighBank r l) (hr2 : IsRoot root2) : Direct.Mapped r l root2 := by
  letI := binding r k
  have typed : ∀ pa : Word, pa.toNat < 2 ^ 38 →
      @Bindings.MemoryType.lookup _ (binding r k).processor (binding r k).memoryType
        (binding r k).cacheControl (stage r l) pa 0 = .ok .Memory_Type_Write_Back :=
    fun pa hp => ((getMemoryType_readOnly pa 0 (stage r k)).2 (stage r l) sc).trans (h.typed pa hp)
  have high : Direct.HighTables (TableBytes c6iMetalLayout) root2 (stage r l).external.ram := by
    rw [stage_ram]; exact hb root2 hr2
  exact @Direct.Enabled.mk (binding r l) root2 (stage r l) h.width typed high

theorem sparseOfTables {who : Fin 16} {m m' : Ram} (s : Sparse (homeOf who) live m)
    (eq : ∀ x, TableBytes c6iMetalLayout x → m'[x]? = m[x]?) : Sparse (homeOf who) live m' := by
  apply s.preserved
  intro x ht
  change (homeOf who).root ≤ x.toNat / 4096 ∧ x.toNat / 4096 < (homeOf who).root + 35 at ht
  have hpt := Transfer.ptRange who
  have hbase : c6iMetalLayout.pageTables.base.toNat = 0x1a00000 := by decide
  have hsize : c6iMetalLayout.pageTables.size = 0x20000000 := by decide
  exact eq x ⟨by omega, by omega⟩

theorem bulkRowAgree {who : Fin 16} {m m' : Ram} (row : BulkRow who m)
    (keep : ∀ x : Word, 0x20d020 ≤ x.toNat → x.toNat < 0x20d1f0 → m'[x]? = m[x]?) :
    BulkRow who m' := by
  have bd1 := (by decide : ∀ j : Fin 16,
    0x20d020 ≤ ((num j.val <<< 3) + 0x20d020).toNat ∧
    ((num j.val <<< 3) + 0x20d020).toNat + 8 ≤ 0x20d1f0) who
  have bd2 := (by decide : ∀ j : Fin 16,
    0x20d020 ≤ ((num j.val <<< 3) + 0x20d120).toNat ∧
    ((num j.val <<< 3) + 0x20d120).toNat + 8 ≤ 0x20d1f0) who
  have bd3 := (by decide : ∀ j : Fin 16,
    0x20d020 ≤ ((num j.val <<< 3) + 0x20d0a0).toNat ∧
    ((num j.val <<< 3) + 0x20d0a0).toNat + 8 ≤ 0x20d1f0) who
  have keepBacked {a : Word} (rd : Backed m a 8) (lo : 0x20d020 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x20d1f0) :
      Backed m' a 8 :=
    ⟨rd.lo, rd.hi, fun j hj => by rw [keep _ (by rw [rd.addr hj]; omega) (by rw [rd.addr hj]; omega)]; exact rd.live j hj⟩
  refine ⟨⟨?_, ?_, keepBacked row.baseRead bd1.1 bd1.2, keepBacked row.pml4Read bd2.1 bd2.2⟩,
    ?_, keepBacked row.sizeRead bd3.1 bd3.2⟩
  · exact (memLoad_congr fun i hi => by
      simp only [memByte, PhysicalMemory.read]
      rw [keep _ (by rw [Pipes.small_add (by omega)]; omega) (by rw [Pipes.small_add (by omega)]; omega)]).trans row.slotBase
  · exact (memLoad_congr fun i hi => by
      simp only [memByte, PhysicalMemory.read]
      rw [keep _ (by rw [Pipes.small_add (by omega)]; omega) (by rw [Pipes.small_add (by omega)]; omega)]).trans row.slotPml4
  · exact (memLoad_congr fun i hi => by
      simp only [memByte, PhysicalMemory.read]
      rw [keep _ (by rw [Pipes.small_add (by omega)]; omega) (by rw [Pipes.small_add (by omega)]; omega)]).trans row.slotSize

theorem mappedAgree {d : Harness.Pipe} {wr : Bool} {m m' : Ram}
    (wire : PipeMapped m d wr)
    (descEq : ∀ i < 4, m'[Pipes.descriptorAt d wr + BitVec.ofNat 64 i]? =
      m[Pipes.descriptorAt d wr + BitVec.ofNat 64 i]?)
    (fileEq : ∀ i < 24, m'[Pipes.openAt d wr + BitVec.ofNat 64 i]? =
      m[Pipes.openAt d wr + BitVec.ofNat 64 i]?)
    (peerEq : ∀ i < 4, m'[Pipes.base d + (if wr then 4 else 8) + BitVec.ofNat 64 i]? =
      m[Pipes.base d + (if wr then 4 else 8) + BitVec.ofNat 64 i]?) :
    PipeMapped m' d wr := by
  have openEq (off : Nat) (ho : off + 4 ≤ 24) :
      ramReadU32 m' (Pipes.openAt d wr + BitVec.ofNat 64 off) =
      ramReadU32 m (Pipes.openAt d wr + BitVec.ofNat 64 off) := by
    apply Pipes.word_congr
    intro j hj
    have hadd : Pipes.openAt d wr + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
        Pipes.openAt d wr + BitVec.ofNat 64 (off + j) := by
      rw [BitVec.add_assoc, ←BitVec.ofNat_add]
    rw [hadd]
    exact congrArg (fun o : Option UInt8 => o.getD 0) (fileEq (off + j) (by omega))
  have hDesc : ramReadU32 m' (Pipes.descriptorAt d wr) = ramReadU32 m (Pipes.descriptorAt d wr) :=
    Pipes.word_congr fun j hj => congrArg (fun o : Option UInt8 => o.getD 0) (descEq j hj)
  have hOpen4 : ramReadU32 m' (Pipes.openAt d wr + 4) = ramReadU32 m (Pipes.openAt d wr + 4) :=
    openEq 4 (by decide)
  have hOpen8 : ramReadU32 m' (Pipes.openAt d wr + 8) = ramReadU32 m (Pipes.openAt d wr + 8) :=
    openEq 8 (by decide)
  refine ⟨⟨by rw [hDesc]; exact wire.toRouted.number,
      by rw [hOpen4]; exact wire.toRouted.kind,
      by rw [hOpen8]; exact wire.toRouted.channel⟩,
    ⟨wire.slot.lo, wire.slot.hi, fun j hj => by rw [descEq j (by omega)]; exact wire.slot.live j hj⟩,
    ⟨wire.kindBytes.lo, wire.kindBytes.hi, fun j hj => by
      have hadd : Pipes.openAt d wr + 4 + BitVec.ofNat 64 j = Pipes.openAt d wr + BitVec.ofNat 64 (4 + j) := by
        rw [BitVec.add_assoc]; exact congrArg (Pipes.openAt d wr + ·) (BitVec.ofNat_add 4 j).symm
      rw [hadd, fileEq (4 + j) (by omega), ←hadd]; exact wire.kindBytes.live j hj⟩,
    ⟨wire.linkBytes.lo, wire.linkBytes.hi, fun j hj => by
      have hadd : Pipes.openAt d wr + 8 + BitVec.ofNat 64 j = Pipes.openAt d wr + BitVec.ofNat 64 (8 + j) := by
        rw [BitVec.add_assoc]; exact congrArg (Pipes.openAt d wr + ·) (BitVec.ofNat_add 8 j).symm
      rw [hadd, fileEq (8 + j) (by omega), ←hadd]; exact wire.linkBytes.live j hj⟩,
    ⟨wire.peer.lo, wire.peer.hi, fun j hj => by rw [peerEq j (by omega)]; exact wire.peer.live j hj⟩⟩

theorem descriptorAt_in_fds (d : Harness.Pipe) (wr : Bool) :
    ∀ i < 4, area (field (actor d wr) 776) 128 (Pipes.descriptorAt d wr + BitVec.ofNat 64 i).toNat := by
  have hb : (field (actor d wr) 776).toNat ≤ (Pipes.descriptorAt d wr).toNat ∧
      (Pipes.descriptorAt d wr).toNat + 4 ≤ (field (actor d wr) 776).toNat + 128 := by
    cases d <;> cases wr <;> decide
  intro i hi
  have ba := Pipes.small_add (a := Pipes.descriptorAt d wr) (i := i) (by have := Pipes.descriptor_bound d wr; omega)
  unfold area; omega

theorem openAt_in_files (d : Harness.Pipe) (wr : Bool) :
    ∀ i < 24, 0x211d60 ≤ (Pipes.openAt d wr + BitVec.ofNat 64 i).toNat ∧
      (Pipes.openAt d wr + BitVec.ofNat 64 i).toNat < 0x212960 := by
  have hb : 0x211d60 ≤ (Pipes.openAt d wr).toNat ∧ (Pipes.openAt d wr).toNat + 24 ≤ 0x212960 := by
    cases d <;> cases wr <;> decide
  intro i hi
  have ba := Pipes.small_add (a := Pipes.openAt d wr) (i := i) (by omega)
  omega

theorem peerAt_bounds (d : Harness.Pipe) (wr : Bool) {i : Nat} (hi : i < 4) :
    (Pipes.base d).toNat + 4 ≤ (Pipes.base d + (if wr then 4 else 8) + BitVec.ofNat 64 i).toNat ∧
    (Pipes.base d + (if wr then 4 else 8) + BitVec.ofNat 64 i).toNat < (Pipes.base d).toNat + 12 ∧
    0x212960 ≤ (Pipes.base d + (if wr then 4 else 8) + BitVec.ofNat 64 i).toNat ∧
    (Pipes.base d + (if wr then 4 else 8) + BitVec.ofNat 64 i).toNat < 0x222ae0 := by
  have hb : (Pipes.base d).toNat + 4 ≤ (Pipes.base d + (if wr then 4 else 8)).toNat ∧
      (Pipes.base d + (if wr then 4 else 8)).toNat + 4 ≤ (Pipes.base d).toNat + 12 ∧
      0x212960 ≤ (Pipes.base d).toNat ∧ (Pipes.base d).toNat + 4120 ≤ 0x222ae0 := by
    cases d <;> cases wr <;> decide
  have ba := Pipes.small_add (a := Pipes.base d + (if wr then 4 else 8)) (i := i) (by omega)
  omega

theorem userByte_in_slot {who : Fin 16} {len : Nat} (spSpan : Span live buf.toNat len)
    {j : Nat} (hj : j < len) :
    (c6iMetalLayout.slotBase who).toNat ≤ (userByte who buf j).toNat ∧
    (userByte who buf j).toNat < (c6iMetalLayout.slotBase who).toNat + c6iMetalLayout.slotSize who := by
  rw [userByte_shift who spSpan hj]
  have hm := mappedAfter spSpan hj
  have hnat := userNat (homeOf who) hm
  have hbase : (homeOf who).data * 4096 = (c6iMetalLayout.slotBase who).toNat := (layouts who).2.2.2.1
  have hcap := (layouts who).2.2.2.2.2.1
  have hlo := hm.1
  have hhi := hm.2.1
  unfold extent at hcap hhi
  omega

theorem pipeReadMask_to_syscallWrites {len : Nat} (hlen : len ≤ 4096)
    (spSpan : Span live buf.toNat len) (x : Word)
    (h : PipeReadMask sp d (actor d false) buf len x) :
    syscallWrites sp (actor d false) (num len) x.toNat := by
  have hne : num len ≠ Sched.block := by
    intro eq
    have h1 := congrArg BitVec.toNat eq
    have h2 : (num len).toNat = len := by unfold num; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h3 : Sched.block.toNat = 0x4000000000000000 := by decide
    omega
  rcases h with hs | hr | ⟨j, hj, rfl⟩
  · exact .inl hs
  · refine .inr ⟨hne, ?_⟩
    rcases hr with hr1 | hr2
    · have bd : 0x212960 ≤ (Pipes.base d).toNat ∧ (Pipes.base d).toNat + 4120 ≤ 0x222ae0 := by cases d <;> decide
      exact .inl ⟨by omega, by omega⟩
    · unfold chunkMax at hr2
      exact .inr (.inl ⟨by omega, by omega⟩)
  · exact .inr ⟨hne, .inr (.inr (userByte_in_slot spSpan hj))⟩

theorem trailWaits {A : Nat → Prop} {t : Nat} (tr : Trail r (k+n) (k+t) A)
    (off : ∀ y, A y → y < 0x212960 ∨ 0x1200000 ≤ y) (fr : Frames r k n) :
    Waits r k n t := by
  have le : n ≤ t := Nat.le_of_add_le_add_left tr.order
  have walk (delta : Nat) (hi : n + delta ≤ t) : Waits r k n (n + delta) := by
    induction delta with
    | zero => exact .refl fr
    | succ d ih =>
      have a := ih (by omega)
      have stat : ∀ e, Pipes.Stationary r (k + (n + d)) e :=
        stationaryOfPipeEq fun x h1 h2 =>
          tr.tick (k + (n + d)) (by omega) (by omega) x (by omega)
            (fun hA => by rcases off x.toNat hA with ha | hb <;> omega)
      exact a.add (.of_all a.frames stat) (tr.quiet (k + (n + d)) (by omega) (by omega))
  have hres := walk (t - n) (by omega)
  rwa [Nat.add_sub_of_le le] at hres

theorem trailWindow {A : Nat → Prop} {t : Nat} (tr : Trail r (k+n) (k+t) A)
    (off : ∀ y, A y → y < 0x212960 ∨ 0x1200000 ≤ y) (w : Window r k n d) :
    Window r k t d := by
  have wt := trailWaits tr off w.frames
  have eqPipe : ∀ x : Word, 0x212960 ≤ x.toNat → x.toNat < 0x62a980 →
      (M r (k+t))[x]? = (M r (k+n))[x]? := fun x h1 h2 =>
    tr.byte x (.inl (by omega)) (fun hA => by rcases off x.toNat hA with ha | hb <;> omega)
  have hd : (Pipes.slot r k t d).buffer.head = (Pipes.slot r k n d).buffer.head := by
    have hv := Pipes.headVal d
    have bd := baseLow d
    exact congrArg UInt32.toNat (Pipes.word_congr fun j hj => by
      have ba := Pipes.small_add (a := Pipes.base d + 12) (i := j) (by omega)
      have hlo : 0x212960 ≤ (Pipes.base d).toNat := by cases d <;> decide
      exact congrArg (fun o : Option UInt8 => o.getD 0) (eqPipe _ (by omega) (by omega)))
  have ar : Pipes.Area (M r (k+t)) d := by
    intro x hx
    have hbd := region_disjoint_low hx
    rw [eqPipe x hbd.1 hbd.2]
    exact w.area x hx
  exact ⟨wt.frames, wt.live w.live, w.sync.move wt hd, ar⟩

theorem userLandedWaits {t : Nat} (u : UserLanded r (k+n) (k+t) root NoMask)
    (fr : Frames r k n) : Waits r k n t := by
  have le : n ≤ t := Nat.le_of_add_le_add_left u.order
  have walk (delta : Nat) (hi : n + delta ≤ t) : Waits r k n (n + delta) := by
    induction delta with
    | zero => exact .refl fr
    | succ d ih =>
      have a := ih (by omega)
      have stat : ∀ e, Pipes.Stationary r (k + (n + d)) e :=
        stationaryOfPipeEq fun x _ h2 =>
          u.tick (k + (n + d)) (by omega) (by omega) x (by omega) id
      exact a.add (.of_all a.frames stat) (u.quiet (k + (n + d)) (by omega) (by omega))
  have hres := walk (t - n) (by omega)
  rwa [Nat.add_sub_of_le le] at hres

theorem userLandedWindow {t : Nat} (u : UserLanded r (k+n) (k+t) root NoMask)
    (w : Window r k n d) : Window r k t d := by
  have wt := userLandedWaits u w.frames
  have hd : (Pipes.slot r k t d).buffer.head = (Pipes.slot r k n d).buffer.head := by
    have hv := Pipes.headVal d
    have bd := baseLow d
    exact congrArg UInt32.toNat (Pipes.word_congr fun j hj => by
      have ba := Pipes.small_add (a := Pipes.base d + 12) (i := j) (by omega)
      exact congrArg (fun o : Option UInt8 => o.getD 0) (u.frame _ (.inl (by omega)) id))
  have ar : Pipes.Area (M r (k+t)) d := fun x hx => by
    have hbd := region_disjoint_low hx
    rw [u.frame x (.inl (by omega)) id]
    exact w.area x hx
  exact ⟨wt.frames, wt.live w.live, w.sync.move wt hd, ar⟩

theorem flowWaitsGeneral {P : Word → Prop} {t : Nat} (fl : Flow r (k+n) (k+t) P)
    (off : ∀ x : Word, 0x212960 ≤ x.toNat → x.toNat < 0x62a980 → ¬ P x) (fr : Frames r k n) :
    Waits r k n t := by
  have le : n ≤ t := Nat.le_of_add_le_add_left fl.order
  have walk (delta : Nat) (hi : n + delta ≤ t) : Waits r k n (n + delta) := by
    induction delta with
    | zero => exact .refl fr
    | succ d ih =>
      have a := ih (by omega)
      have stat : ∀ e, Pipes.Stationary r (k + (n + d)) e :=
        stationaryOfPipeEq fun x h1 h2 =>
          fl.tick (k + (n + d)) (by omega) (by omega) x (by omega) (off x h1 (by omega))
      exact a.add (.of_all a.frames stat) (fl.quiet (k + (n + d)) (by omega) (by omega))
  have hres := walk (t - n) (by omega)
  rwa [Nat.add_sub_of_le le] at hres

theorem flowWindowGeneral {P : Word → Prop} {t : Nat} (fl : Flow r (k+n) (k+t) P)
    (off : ∀ x : Word, 0x212960 ≤ x.toNat → x.toNat < 0x62a980 → ¬ P x) (w : Window r k n d) :
    Window r k t d := by
  have wt := flowWaitsGeneral fl off w.frames
  have hd : (Pipes.slot r k t d).buffer.head = (Pipes.slot r k n d).buffer.head := by
    have hv := Pipes.headVal d
    have bd := baseLow d
    have hlo : 0x212960 ≤ (Pipes.base d).toNat := by cases d <;> decide
    exact congrArg UInt32.toNat (Pipes.word_congr fun j hj => by
      have ba := Pipes.small_add (a := Pipes.base d + 12) (i := j) (by omega)
      exact congrArg (fun o : Option UInt8 => o.getD 0)
        (fl.frame _ (.inl (by omega)) (off _ (by omega) (by omega))))
  have ar : Pipes.Area (M r (k+t)) d := fun x hx => by
    have hbd := region_disjoint_low hx
    rw [fl.frame x (.inl (by omega)) (off x hbd.1 hbd.2)]
    exact w.area x hx
  exact ⟨wt.frames, wt.live w.live, w.sync.move wt hd, ar⟩

theorem trailHoldsBytes {A : Nat → Prop} {data : List UInt8}
    (tr : Trail r k l A) (bound : ∀ y, A y → y < 2^32)
    (h : HoldsBytes (M r k) a data) : HoldsBytes (M r l) a data := by
  intro i hi
  obtain ⟨hlo, hval⟩ := h i hi
  refine ⟨hlo, ?_⟩
  rw [tr.byte _ (.inr (.inr hlo)) (fun hA => by have := bound _ hA; omega)]
  exact hval

theorem userLandedHoldsBytes {data : List UInt8}
    (u : UserLanded r k l root NoMask) (h : HoldsBytes (M r k) a data) :
    HoldsBytes (M r l) a data := by
  intro i hi
  obtain ⟨hlo, hval⟩ := h i hi
  refine ⟨hlo, ?_⟩
  rw [u.frame _ (.inr (.inr hlo)) id]
  exact hval

theorem flowResident {P : Word → Prop} {who : Fin 16} {len : Nat}
    (fl : Flow r k l P) (off : ∀ x : Word, remoteByte x → ¬ P x)
    (spSpan : Span live buf.toNat len) (res : Resident (M r k) who buf len) :
    Resident (M r l) who buf len := by
  intro i hi
  have hlo := (userByte_bounds who spSpan hi).1
  rw [fl.frame _ (.inr (.inr hlo)) (off _ (.inr hlo))]
  exact res i hi

theorem trailResident {A : Nat → Prop} {who : Fin 16} {len : Nat}
    (tr : Trail r k l A) (bound : ∀ y, A y → y < 2^32)
    (spSpan : Span live buf.toNat len) (res : Resident (M r k) who buf len) :
    Resident (M r l) who buf len := by
  intro i hi
  have hlo := (userByte_bounds who spSpan hi).1
  rw [tr.byte _ (.inr (.inr hlo)) (fun hA => by have := bound _ hA; omega)]
  exact res i hi

theorem journalEmpty (w : Window r k n d) (empty : used r (k+n) d = 0) :
    taken r k n d = sent r k n d := by
  have acc := (w.frames.account d).1
  have hrest : (Pipes.record r k n d).rest (Pipes.slot r k n d) = [] := by
    unfold Pipes.Journal.rest
    rw [w.live, Option.getD_none]
    apply List.eq_nil_of_length_eq_zero
    rw [Pipes.length_data]
    exact empty
  rw [hrest, List.append_nil] at acc
  exact acc

theorem journalAfterSend {pub stop : Nat} {data : List UInt8}
    (w0 : Window r k n d) (empty : used r (k+n) d = 0)
    (sing : Single r k n pub stop (.send d data)) (wStop : Window r k stop d) :
    sent r k stop d = sent r k n d ++ data ∧
    taken r k stop d = taken r k n d ∧
    used r (k+stop) d = data.length ∧
    (Pipes.current r k stop d).peek data.length = data := by
  have wtPre : Waits r k n pub :=
    ⟨sing.event.order, sing.event.frames.cut (Nat.le_succ pub),
     sing.event.pending, fun j lo hi => sing.event.quiet j lo (Nat.le_of_lt hi)⟩
  have hPre : Pipes.record r k pub d = Pipes.record r k n d := wtPre.same d
  have hPost : Pipes.record r k stop d = Pipes.record r k (pub + 1) d := sing.tail.same d
  have hEff := sing.event.effect d
  simp only [Pipes.Transfer.out, Pipes.Transfer.incoming, ↓reduceIte] at hEff
  have hSent : sent r k stop d = sent r k n d ++ data := by
    change (Pipes.record r k stop d).sent = (Pipes.record r k n d).sent ++ data
    rw [hPost]
    change sent r k (pub + 1) d = _
    rw [Pipes.sent_next, hEff.1]
    change (Pipes.record r k pub d).sent ++ data = _
    rw [hPre]
  have hTaken : taken r k stop d = taken r k n d := by
    change (Pipes.record r k stop d).taken = (Pipes.record r k n d).taken
    rw [hPost]
    change taken r k (pub + 1) d = _
    rw [Pipes.taken_next, hEff.2, List.append_nil]
    change (Pipes.record r k pub d).taken = _
    rw [hPre]
  have hEq0 : taken r k n d = sent r k n d := journalEmpty w0 empty
  have acc := (wStop.frames.account d).1
  unfold Pipes.Journal.rest at acc
  rw [wStop.live, Option.getD_none, hTaken, hEq0, hSent] at acc
  have hQueue : (Pipes.current r k stop d).queue.data = data := List.append_cancel_left acc
  have hUsed : used r (k+stop) d = data.length := by
    have hlen := Pipes.length_data (Pipes.current r k stop d)
    rw [hQueue] at hlen
    exact hlen.symm
  have hPeek : (Pipes.current r k stop d).peek data.length = data := by
    rw [←hUsed]
    exact hQueue
  exact ⟨hSent, hTaken, hUsed, hPeek⟩

theorem journalAfterTake {retCut stop : Nat} {data : List UInt8}
    (hBal : taken r k n d ++ data = sent r k n d)
    (sing : Single r k n retCut stop (.take d data)) (wStop : Window r k stop d) :
    sent r k stop d = sent r k n d ∧
    taken r k stop d = taken r k n d ++ data ∧
    taken r k stop d = sent r k stop d ∧
    used r (k+stop) d = 0 := by
  have wtPre : Waits r k n retCut :=
    ⟨sing.event.order, sing.event.frames.cut (Nat.le_succ retCut),
     sing.event.pending, fun j lo hi => sing.event.quiet j lo (Nat.le_of_lt hi)⟩
  have hPre : Pipes.record r k retCut d = Pipes.record r k n d := wtPre.same d
  have hPost : Pipes.record r k stop d = Pipes.record r k (retCut + 1) d := sing.tail.same d
  have hEff := sing.event.effect d
  simp only [Pipes.Transfer.out, Pipes.Transfer.incoming, ↓reduceIte] at hEff
  have hSent : sent r k stop d = sent r k n d := by
    change (Pipes.record r k stop d).sent = (Pipes.record r k n d).sent
    rw [hPost]
    change sent r k (retCut + 1) d = _
    rw [Pipes.sent_next, hEff.1, List.append_nil]
    change (Pipes.record r k retCut d).sent = _
    rw [hPre]
  have hTaken : taken r k stop d = taken r k n d ++ data := by
    change (Pipes.record r k stop d).taken = (Pipes.record r k n d).taken ++ data
    rw [hPost]
    change taken r k (retCut + 1) d = _
    rw [Pipes.taken_next, hEff.2]
    change (Pipes.record r k retCut d).taken ++ data = _
    rw [hPre]
  have hMatch : taken r k stop d = sent r k stop d := by rw [hTaken, hSent, hBal]
  have acc := (wStop.frames.account d).1
  unfold Pipes.Journal.rest at acc
  rw [wStop.live, Option.getD_none, hMatch] at acc
  have hNil : (Pipes.current r k stop d).queue.data = [] := by
    have := List.append_cancel_left (acc.trans (List.append_nil _).symm)
    exact this
  have hUsed : used r (k+stop) d = 0 := by
    have hlen := Pipes.length_data (Pipes.current r k stop d)
    rw [hNil] at hlen
    exact hlen.symm
  exact ⟨hSent, hTaken, hMatch, hUsed⟩

theorem actor_ne (d : Harness.Pipe) : actor d false ≠ actor d true := by
  cases d <;> decide

def rrDist (a b : Slot) : Nat := (b.val + 16 - (a.val + 1)) % 16

theorem rrDist_lt (a b : Slot) : rrDist a b < 16 := Nat.mod_lt _ (by decide)

theorem rrDist_hit (a b : Slot) (ne : a ≠ b) : candidate (some a) (rrDist a b) = b := by
  have all : ∀ x y : Slot, x ≠ y → candidate (some x) (rrDist x y) = y := by decide +kernel
  exact all a b ne

theorem rrDist_miss (a b : Slot) (ne : a ≠ b) (j : Nat) (hj : j < rrDist a b) :
    candidate (some a) j ≠ a ∧ candidate (some a) j ≠ b := by
  have all : ∀ x y : Slot, x ≠ y → ∀ t : Slot, t.val < rrDist x y →
      candidate (some x) t.val ≠ x ∧ candidate (some x) t.val ≠ y := by decide +kernel
  have hlt := rrDist_lt a b
  exact all a b ne ⟨j, by omega⟩ hj

theorem turn1Plan (a b : Slot) (ne : a ≠ b)
    (stateB : D r k (field b 688) 32 = 1)
    (others : ∀ s : Slot, s ≠ a → s ≠ b → D r k (field s 688) 32 ≠ 1 ∧ D r k (field s 688) 32 ≠ 2) :
    Plan r k (some a) (rrDist a b) b none := by
  refine ⟨rrDist_lt a b, rrDist_hit a b ne, ?_, stateB⟩
  intro j hj
  obtain ⟨na, nb⟩ := rrDist_miss a b ne j hj
  have hs := others (candidate (some a) j) na nb
  exact ⟨hs.1, fun blk => absurd blk hs.2⟩

def RetryPost (r : KernelRun) (k : Nat) (d : Harness.Pipe) (bufR : Word)
    (data : List UInt8) (u1 u2 : Nat) : Prop :=
  ∃ m1 m2 retCut : Nat,
    u1 = k + m1 ∧ u2 = k + m2 ∧ m1 ≤ retCut ∧ retCut < m2 ∧
    Window r k m2 d ∧
    Single r k m1 retCut m2 (.take d data) ∧
    HoldsBytes (M r u2) (userAt (homeOf (actor d false)) bufR) data ∧
    ∀ x : Word,
      (c6iMetalLayout.slotBase (actor d false)).toNat ≤ x.toNat →
      x.toNat < (c6iMetalLayout.slotBase (actor d false)).toNat + c6iMetalLayout.slotSize (actor d false) →
      (∀ j < data.length, x ≠ userByte (actor d false) bufR j) →
      (M r u2)[x]? = (M r u1)[x]?

theorem readRetryCallback {m0 : Nat} {data : List UInt8} {bufR askedR : Word}
    (o : Ordinary r)
    (w0 : Window r k m0 d)
    (wireR : PipeMapped (M r (k+m0)) d false)
    (highBank0 : HighBank r (k+m0))
    (mapped0 : Direct.Mapped r (k+m0) (c6iMetalLayout.slotPml4 (actor d true)))
    (bulkR : BulkRow (actor d false) (M r (k+m0)))
    (sparseR : Sparse (homeOf (actor d false)) live (M r (k+m0)))
    (spanR : Span live bufR.toNat data.length)
    (resR : Resident (M r (k+m0)) (actor d false) bufR data.length)
    (tfNr : D r (k+m0) (row (actor d false) 14) 64 = 0)
    (tfFd : D r (k+m0) (row (actor d false) 9) 64 = num (fd d false).val)
    (tfBuf : D r (k+m0) (row (actor d false) 10) 64 = bufR)
    (tfCnt : D r (k+m0) (row (actor d false) 11) 64 = askedR)
    (posLen : 0 < data.length) (capLen : data.length ≤ 4096)
    (askedPos : askedR ≠ 0) (askedFit : data.length ≤ amount askedR)
    (occEq : used r (k+m0) d = data.length)
    (peekEq : (Pipes.current r k m0 d).peek data.length = data)
    (rootOk : IsRoot root) :
    Callback r (k+m0) root (actor d false) (num data.length)
      (RetryPost r k d bufR data) := by
  intro u1 sp tr hHere hRdi hRsp hRoom hTop _
  let reader := actor d false
  obtain ⟨delta, hDelta⟩ := Nat.exists_eq_add_of_le tr.order
  let m1 := m0 + delta
  have hu1 : u1 = k + m1 := by omega
  subst hu1
  have offStack : ∀ y, stackByte y → y < 0x212960 ∨ 0x1200000 ≤ y := fun _ h => .inr h.1
  have w1 : Window r k m1 d := trailWindow tr offStack w0
  have wt1 : Waits r k m0 m1 := trailWaits tr offStack w0.frames
  have wire1 : PipeMapped (M r (k+m1)) d false := by
    refine mappedAgree wireR (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_)
    · have bd := Pipes.descriptor_bound d false
      have ba := Pipes.small_add (a := Pipes.descriptorAt d false) (i := j) (by omega)
      exact tr.byte _ (.inl (by omega)) (fun hs => by have := hs.1; omega)
    · have ho := openAt_in_files d false j hj
      exact tr.byte _ (.inl (by omega)) (fun hs => by have := hs.1; omega)
    · have hp := peerAt_bounds d false hj
      exact tr.byte _ (.inl (by omega)) (fun hs => by have := hs.1; omega)
  have hb1 : HighBank r (k+m1) :=
    highBank0.trail tr (fun x hx hs => by have := tableBytes_bounds hx; have := hs.2; omega)
  have map1 : Direct.Mapped r (k+m1) root :=
    mappedOfCtrl mapped0 tr.ctrl.1 hb1 rootOk
  have bulk1 : BulkRow reader (M r (k+m1)) :=
    bulkRowAgree bulkR fun x h1 h2 => tr.byte x (.inl (by omega)) (fun hs => by have := hs.1; omega)
  have sparse1 : Sparse (homeOf reader) live (M r (k+m1)) :=
    sparseOfTables sparseR fun x hx => tr.byte x (.inr (.inl hx)) (fun hs => by have := tableBytes_bounds hx; have := hs.2; omega)
  have res1 : Resident (M r (k+m1)) reader bufR data.length :=
    trailResident tr (fun _ hs => by have := hs.2; omega) spanR resR
  have eqRow (j : Nat) (hj : j < 22) : D r (k+m1) (tfWord reader j) 64 = D r (k+m0) (row reader j) 64 := by
    rw [tfWord_eq_row reader hj]
    exact tr.read _ _ (by rw [rowNat reader hj]; omega) (fun y hy hs => by
      unfold area at hy; rw [rowNat reader hj] at hy; have := hs.1; omega)
  have used1 : used r (k+m1) d = data.length := by
    have hbd := baseLow d
    have hlo : 0x212960 ≤ (Pipes.base d).toNat := by cases d <;> decide
    have hcv := Pipes.countVal d
    have eqU : used r (k+m1) d = used r (k+m0) d := by
      unfold used sampleAt Pipes.sample Harness.Ring.used
      dsimp only
      exact congrArg UInt32.toNat (Pipes.word_congr fun j hj => by
        have ba := Pipes.small_add (a := Pipes.base d + 16) (i := j) (by omega)
        exact congrArg (fun o : Option UInt8 => o.getD 0)
          (tr.byte _ (.inl (by omega)) (fun hs => by have := hs.1; omega)))
    exact eqU.trans occEq
  have peek1 : (Pipes.current r k m1 d).peek data.length = data := by
    have eqP : (Pipes.current r k m1 d).peek data.length = (Pipes.current r k m0 d).peek data.length := by
      unfold Harness.Ring.peek Harness.Ring.index Pipes.current Pipes.Journal.view
      rw [wt1.same d]
      apply congrArg List.ofFn
      funext j
      have hj := Nat.mod_lt ((Pipes.record r k m0 d).front + j.val) (by decide : 0 < chunkMax)
      have cv := Pipes.cellVal d hj
      have bd := baseLow d
      have hlo : 0x212960 ≤ (Pipes.base d).toNat := by cases d <;> decide
      unfold chunkMax at hj cv
      have hcell := tr.byte (Pipes.cell d (((Pipes.record r k m0 d).front + j.val) % 4096))
        (.inl (by omega)) (fun hs => by have := hs.1; omega)
      exact congrArg (fun o : Option UInt8 => o.getD 0) hcell
    exact eqP.trans peekEq
  have route1 : decision r (k+m1) d false askedR = .copy data.length := by
    unfold decision choose
    simp only [Bool.false_eq_true, ↓reduceIte, askedPos]
    have hne : (sampleAt r (k+m1) d).buffer.used ≠ 0 := by change used r (k+m1) d ≠ 0; omega
    simp only [hne, ↓reduceIte]
    have hmin : min (sampleAt r (k+m1) d).buffer.used (amount askedR) = data.length := by
      change min (used r (k+m1) d) (amount askedR) = data.length; omega
    rw [hmin]
  have hFree : Space (M r (k+m1)) sp 19 := by
    have mkSpace (depth : Nat) (a0 : Word) (hlo : stackFloor + 8 * depth ≤ a0.toNat)
        (hhi : a0.toNat ≤ 0x1600000) : Space (M r (k+m1)) a0 depth := by
      induction depth generalizing a0 with
      | zero => exact True.intro
      | succ depth ih =>
        have sub8 : (a0 - 8).toNat = a0.toNat - 8 := by
          rw [BitVec.toNat_sub_of_le (by change 8 ≤ a0.toNat; omega)]; rfl
        exact ⟨hHere.bank.cell (by omega) (by omega), ih (a0 - 8) (by omega) (by omega)⟩
    have := hRoom.floor; have := hRoom.hi
    exact mkSpace 19 sp (by omega) (by omega)
  have hRsp' : reg (stage r (k+m1)) 4 = sp := hRsp
  have ent1 : Entering r (k+m1) root 0x208280 0x20858a 19 :=
    ⟨hHere.dest, ⟨hRsp' ▸ hFree, hRsp' ▸ ⟨hTop, True.intro⟩⟩, by decide⟩
  have ctx1 : CopyContext r (k+m1) root reader live bufR data.length :=
    ⟨map1, bulk1, sparse1, spanR, res1⟩
  obtain ⟨_, _, rest, w2, sing2, bytes2, fl2⟩ :=
    doSyscallReadComplete o ent1 w1 wire1 hRdi
      ⟨bankTfWordBacked hHere.bank reader 14 (by decide), (eqRow 14 (by decide)).trans tfNr⟩
      ⟨bankTfWordBacked hHere.bank reader 9 (by decide), (eqRow 9 (by decide)).trans tfFd⟩
      ⟨bankTfWordBacked hHere.bank reader 10 (by decide), (eqRow 10 (by decide)).trans tfBuf⟩
      ⟨bankTfWordBacked hHere.bank reader 11 (by decide), (eqRow 11 (by decide)).trans tfCnt⟩
      route1 ctx1
  rw [peek1] at sing2 bytes2
  let uR := afterRead (m1 + 21) (checkCost bufR data.length) (copyCost bufR data.length) data.length
  let m2 := uR + 19
  have fl2' : Flow r (k+m1) (k+m2) (PipeReadMask sp d reader bufR data.length) := by
    rwa [hRsp'] at fl2
  have offTables : ∀ x : Word, TableBytes c6iMetalLayout x → ¬ PipeReadMask sp d reader bufR data.length x := by
    intro x hx hm
    have htb := tableBytes_bounds hx
    rcases hm with hs | hr | ⟨j, hj, rfl⟩
    · have := hs.2; have := hRoom.hi; omega
    · have := region_disjoint_low hr; omega
    · have := (userByte_bounds reader spanR hj).1; omega
  have bank2 : Bank r (k+m2) := bankFlow hHere.bank fl2' offTables
  have tr2 : Trail r (k+m1) (k+m2) (syscallWrites sp reader (num data.length)) :=
    flowToTrail fl2' (pipeReadMask_to_syscallWrites capLen spanR)
  have outside2 : ∀ x : Word,
      (c6iMetalLayout.slotBase reader).toNat ≤ x.toNat →
      x.toNat < (c6iMetalLayout.slotBase reader).toNat + c6iMetalLayout.slotSize reader →
      (∀ j < data.length, x ≠ userByte reader bufR j) →
      (M r (k+m2))[x]? = (M r (k+m1))[x]? := by
    intro x hlo _ hne
    have h232 : 2^32 ≤ (c6iMetalLayout.slotBase reader).toNat :=
      (by decide +kernel : ∀ s : Slot, 2^32 ≤ (c6iMetalLayout.slotBase s).toNat) reader
    exact fl2'.frame x (.inr (.inr (by omega))) (by
      rintro (hs | hr | ⟨j, hj, rfl⟩)
      · have := hs.2; have := hRoom.hi; omega
      · have := region_disjoint_low hr; omega
      · exact hne j hj rfl)
  refine ⟨k+m2, ⟨⟨⟨rest.dest, bank2⟩, tr2⟩, rest.ptr.trans (congrArg (· + 8) hRsp),
      rest.answer, rest.saved⟩,
    m1, m2, uR + 7, rfl, rfl, ?_, by omega, w2, sing2, bytes2, outside2⟩
  exact sing2.event.order

structure ExchangeEntry (r : KernelRun) (k n0 : Nat) (d : Harness.Pipe)
    (oldFpu : Option Slot) (liveR : Present) (bufR askedR : Word) (dataLen : Nat) : Prop where
  reached : Reached r (k+n0) (c6iMetalLayout.slotPml4 (actor d false)) 0x207070
  bank : Bank r (k+n0)
  userRspWr : Writable (M r (k+n0)) userRspAddr 8
  highBank : HighBank r (k+n0)
  mapped : Direct.Mapped r (k+n0) (c6iMetalLayout.slotPml4 (actor d false))
  sysretHW : SysretHW (stage r (k+n0))
  window : Window r k n0 d
  wireR : PipeMapped (M r (k+n0)) d false
  wireW : PipeMapped (M r (k+n0)) d true
  bulkR : BulkRow (actor d false) (M r (k+n0))
  sparseR : Sparse (homeOf (actor d false)) liveR (M r (k+n0))
  spanR : Span liveR bufR.toNat dataLen
  resR : Resident (M r (k+n0)) (actor d false) bufR dataLen
  roots : Roots r (k+n0) (some (actor d false))
  owner : D r (k+n0) 0x20d1f8 32 = key oldFpu
  crW : D r (k+n0) (field (actor d true) 728) 64 = c6iMetalLayout.slotPml4 (actor d true)
  stateR : D r (k+n0) (field (actor d false) 688) 32 = 1
  stateW : D r (k+n0) (field (actor d true) 688) 32 = 1
  otherSlots : ∀ s : Slot, s ≠ actor d false → s ≠ actor d true →
    D r (k+n0) (field s 688) 32 ≠ 1 ∧ D r (k+n0) (field s 688) 32 ≠ 2
  modeR : D r (k+n0) (field (actor d false) 716) 32 = 0
  modeW : D r (k+n0) (field (actor d true) 716) 32 = 0
  writerCs : D r (k+n0) (row (actor d true) 18) 64 = 0x2b
  writerSs : D r (k+n0) (row (actor d true) 21) 64 = 0x23
  writerRip : (D r (k+n0) (row (actor d true) 17) 64).toNat < 2^47
  readerRip : (reg (stage r (k+n0)) 1).toNat < 2^47
  reqNr : reg (stage r (k+n0)) 0 = 0
  reqFd : reg (stage r (k+n0)) 7 = num (fd d false).val
  reqBuf : reg (stage r (k+n0)) 6 = bufR
  reqCount : reg (stage r (k+n0)) 2 = askedR
  askedPos : askedR ≠ 0
  askedFit : dataLen ≤ amount askedR
  empty : used r (k+n0) d = 0
  readerAlive : (sampleAt r (k+n0) d).buffer.reader = true
  writerAlive : (sampleAt r (k+n0) d).buffer.writer = true

structure Turn1Landed (r : KernelRun) (k n0 t1 : Nat) (d : Harness.Pipe) : Prop where
  order : n0 < t1
  covered : r.Covered (k+t1)
  quiet : ∀ j, k + n0 ≤ j → j < k + t1 → NoIssue r j
  cpl3 : (stage r (k+t1)).CPL = 3
  cr3 : (stage r (k+t1)).CR3 = c6iMetalLayout.slotPml4 (actor d true)
  rip : (stage r (k+t1)).RIP = D r (k+n0) (row (actor d true) 17) 64
  rsp : reg (stage r (k+t1)) 4 = D r (k+n0) (row (actor d true) 20) 64
  rax : reg (stage r (k+t1)) 0 = D r (k+n0) (row (actor d true) 14) 64
  rdi : reg (stage r (k+t1)) 7 = D r (k+n0) (row (actor d true) 9) 64
  rsi : reg (stage r (k+t1)) 6 = D r (k+n0) (row (actor d true) 10) 64
  rdx : reg (stage r (k+t1)) 2 = D r (k+n0) (row (actor d true) 11) 64
  rflags : (stage r (k+t1)).RFLAGS =
    BitVec.or (BitVec.and (maskRflags (D r (k+n0) (row (actor d true) 19) 64)) 0x00000000003C7FD7#64) 2#64
  flatCS : FlatCode64 (stage r (k+t1)).CS
  bank : Bank r (k+t1)
  highBank : HighBank r (k+t1)
  window : Window r k t1 d
  waits : Waits r k n0 t1
  sysretHW : SysretHW (stage r (k+t1))
  preExit : ∃ p1, p1 + 31 = t1 ∧
    Reached r (k+p1) (c6iMetalLayout.slotPml4 (actor d true)) 0x2070b7 ∧
    TrapKept (stage r (k+p1)) (stage r (k+t1))
  highPreserved : High (M r (k+t1)) (M r (k+n0))
  bulkPreserved : ∀ x : Word, 0x20d020 ≤ x.toNat → x.toNat < 0x20d1f0 → (M r (k+t1))[x]? = (M r (k+n0))[x]?

structure PeerUserGap (r : KernelRun) (k t1 n1 : Nat) (d : Harness.Pipe)
    (liveW : Present) (bufW askedW : Word) (data : List UInt8) : Prop where
  order : t1 ≤ n1
  reached : Reached r (k+n1) (c6iMetalLayout.slotPml4 (actor d true)) 0x207070
  quiet : ∀ j, k + t1 ≤ j → j < k + n1 → NoIssue r j
  lowKept : ∀ x : Word, x.toNat < 0x1600000 → (M r (k+n1))[x]? = (M r (k+t1))[x]?
  tablesKept : ∀ x : Word, TableBytes c6iMetalLayout x → (M r (k+n1))[x]? = (M r (k+t1))[x]?
  readerRamKept : ∀ x : Word,
    (c6iMetalLayout.slotBase (actor d false)).toNat ≤ x.toNat →
    x.toNat < (c6iMetalLayout.slotBase (actor d false)).toNat + c6iMetalLayout.slotSize (actor d false) →
    (M r (k+n1))[x]? = (M r (k+t1))[x]?
  waits : Waits r k t1 n1
  ctrl : KeptControls (stage r (k+t1)) (stage r (k+n1))
  bulkW : BulkRow (actor d true) (M r (k+n1))
  sparseW : Sparse (homeOf (actor d true)) liveW (M r (k+n1))
  spanW : Span liveW bufW.toNat data.length
  srcBytes : HoldsBytes (M r (k+n1)) (userAt (homeOf (actor d true)) bufW) data
  reqNr : reg (stage r (k+n1)) 0 = 1
  reqFd : reg (stage r (k+n1)) 7 = num (fd d true).val
  reqBuf : reg (stage r (k+n1)) 6 = bufW
  reqCount : reg (stage r (k+n1)) 2 = askedW
  askedPos : askedW ≠ 0
  askedLen : amount askedW = data.length

structure ExchangeResult (r : KernelRun) (k n0 t1 n1 pub retCut t2 : Nat)
    (d : Harness.Pipe) (bufR : Word) (data : List UInt8) : Prop where
  cuts : n0 < t1 ∧ t1 ≤ n1 ∧ n1 ≤ pub ∧ pub < retCut ∧ retCut < t2
  covered : r.Covered (k+t2)
  quiet : ∀ j, k + n0 ≤ j → j < k + t2 → NoIssue r j
  cpl3 : (stage r (k+t2)).CPL = 3
  cr3 : (stage r (k+t2)).CR3 = c6iMetalLayout.slotPml4 (actor d false)
  rip : (stage r (k+t2)).RIP = reg (stage r (k+n0)) 1
  rsp : reg (stage r (k+t2)) 4 = reg (stage r (k+n0)) 4
  rax : reg (stage r (k+t2)) 0 = num data.length
  rdx : reg (stage r (k+t2)) 2 = reg (stage r (k+n0)) 2
  rbx : reg (stage r (k+t2)) 3 = reg (stage r (k+n0)) 3
  rbp : reg (stage r (k+t2)) 5 = reg (stage r (k+n0)) 5
  rsi : reg (stage r (k+t2)) 6 = reg (stage r (k+n0)) 6
  rdi : reg (stage r (k+t2)) 7 = reg (stage r (k+n0)) 7
  r8 : reg (stage r (k+t2)) 8 = reg (stage r (k+n0)) 8
  r9 : reg (stage r (k+t2)) 9 = reg (stage r (k+n0)) 9
  r10 : reg (stage r (k+t2)) 10 = reg (stage r (k+n0)) 10
  r12 : reg (stage r (k+t2)) 12 = reg (stage r (k+n0)) 12
  r13 : reg (stage r (k+t2)) 13 = reg (stage r (k+n0)) 13
  r14 : reg (stage r (k+t2)) 14 = reg (stage r (k+n0)) 14
  r15 : reg (stage r (k+t2)) 15 = reg (stage r (k+n0)) 15
  flatCS : FlatCode64 (stage r (k+t2)).CS
  posLen : 0 < data.length
  capLen : data.length ≤ 4096
  delivered : HoldsBytes (M r (k+t2)) (userAt (homeOf (actor d false)) bufR) data
  readerRamOutside : ∀ x : Word,
    (c6iMetalLayout.slotBase (actor d false)).toNat ≤ x.toNat →
    x.toNat < (c6iMetalLayout.slotBase (actor d false)).toNat + c6iMetalLayout.slotSize (actor d false) →
    (∀ j < data.length, x ≠ userByte (actor d false) bufR j) →
    (M r (k+t2))[x]? = (M r (k+n0))[x]?
  window : Window r k t2 d
  sentEq : sent r k t2 d = sent r k n0 d ++ data
  takenEq : taken r k t2 d = taken r k n0 d ++ data
  drained : used r (k+t2) d = 0
  stepEffect : ∀ i, n0 ≤ i → i < t2 →
    Pipes.Changes r k i (if i = pub then .send d data else if i = retCut then .take d data else .idle)

theorem scheduledPipeExchangeWith {n0 : Nat} {oldFpu : Option Slot}
    {liveR liveW : Present} {bufR askedR bufW askedW : Word} {data : List UInt8}
    (o : Ordinary r) (hw : Hardware r)
    (e : ExchangeEntry r k n0 d oldFpu liveR bufR askedR data.length)
    (n1Of : Nat → Nat)
    (gap : ∀ t1, Turn1Landed r k n0 t1 d →
      PeerUserGap r k t1 (n1Of t1) d liveW bufW askedW data) :
    ∃ t1 pub retCut t2,
      ExchangeResult r k n0 t1 (n1Of t1) pub retCut t2 d bufR data := by
  let reader := actor d false
  let writer := actor d true
  have hNe : reader ≠ writer := actor_ne d
  have hNeSymm : writer ≠ reader := hNe.symm
  have slR := reader.isLt
  have slW := writer.isLt

  obtain ⟨ent1, flE1, rdiE1, rspE1, wordsE1, stkE1⟩ :=
    syscallEntry o e.reached e.userRspWr (bankStackBacked e.bank)
  have offTablesTrap : ∀ x : Word, TableBytes c6iMetalLayout x → ¬ TrapEntryMask x := by
    intro x hx hm; exact TrapEntryMask.offRemote hm (.inl hx)
  have offPipeTrap : ∀ x : Word, 0x212960 ≤ x.toNat → x.toNat < 0x62a980 → ¬ TrapEntryMask x := by
    intro x h1 h2 hm; exact TrapEntryMask.offLow hm h2
  have offProcTrap : ∀ x : Word, 0x20d1f0 ≤ x.toNat → x.toNat < 0x210b10 → ¬ TrapEntryMask x := by
    intro x h1 h2 hm; exact TrapEntryMask.offLow hm (by omega)
  have bankE1 : Bank r (k+(n0+27)) := by
    rw [show k + (n0 + 27) = k + n0 + 27 by omega]; exact bankFlow e.bank flE1 offTablesTrap
  have highBankE1 : HighBank r (k+(n0+27)) := by
    rw [show k + (n0 + 27) = k + n0 + 27 by omega]; exact e.highBank.flow flE1 offTablesTrap
  have wE1 : Window r k (n0+27) d :=
    flowWindowGeneral (by simpa [Nat.add_assoc] using flE1) offPipeTrap e.window
  have wtE1 : Waits r k n0 (n0+27) :=
    flowWaitsGeneral (by simpa [Nat.add_assoc] using flE1) offPipeTrap e.window.frames
  have flE1Eq (a0 : Word) (nb : Nat) (hlo : 0x20d1f0 ≤ a0.toNat) (hhi : a0.toNat + nb / 8 ≤ 0x210b10) :
      D r (k+(n0+27)) a0 nb = D r (k+n0) a0 nb := by
    apply memLoad_congr; intro j hj
    have ba := Pipes.small_add (a := a0) (i := j) (by omega)
    simp only [memByte, PhysicalMemory.read]
    rw [show k + (n0 + 27) = k + n0 + 27 by omega]
    exact congrArg (fun o : Option UInt8 => o.getD 0)
      (flE1.frame _ (.inl (by omega)) (offProcTrap _ (by omega) (by omega)))
  have wireRE1 : PipeMapped (M r (k+(n0+27))) d false := by
    refine mappedAgree e.wireR (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_)
    · have ha := descriptorAt_in_fds d false j hj; unfold area at ha; rw [fieldNat _ (by decide)] at ha
      rw [show k + (n0 + 27) = k + n0 + 27 by omega]
      exact flE1.frame _ (.inl (by omega)) (offProcTrap _ (by omega) (by omega))
    · have ho := openAt_in_files d false j hj
      rw [show k + (n0 + 27) = k + n0 + 27 by omega]
      exact flE1.frame _ (.inl (by omega)) (fun hm => TrapEntryMask.offLow hm (by omega))
    · have hp := peerAt_bounds d false hj
      rw [show k + (n0 + 27) = k + n0 + 27 by omega]
      exact flE1.frame _ (.inl (by omega)) (fun hm => TrapEntryMask.offLow hm (by omega))
  have tfE1 (j : Nat) (hj : j < 22) :
      D r (k+(n0+27)) (kstackTf + num (8 * j)) 64 = (entryTf r (k+n0))[j]'(by simp [entryTf]; exact hj) := by
    have c := wordsGet wordsE1 (by simp [entryTf]; decide) (show j < (entryTf r (k+n0)).length by simp [entryTf]; exact hj)
    rw [show k + (n0 + 27) = k + n0 + 27 by omega]
    exact c.value
  have emptyE1 : used r (k+(n0+27)) d = 0 := by
    have eqU : used r (k+(n0+27)) d = used r (k+n0) d := by
      unfold used sampleAt Pipes.sample Harness.Ring.used; dsimp only
      have hcv := Pipes.countVal d; have bd := baseLow d
      have hlo : 0x212960 ≤ (Pipes.base d).toNat := by cases d <;> decide
      exact congrArg UInt32.toNat (Pipes.word_congr fun j hj => by
        have ba := Pipes.small_add (a := Pipes.base d + 16) (i := j) (by omega)
        rw [show k + (n0 + 27) = k + n0 + 27 by omega]
        exact congrArg (fun o : Option UInt8 => o.getD 0)
          (flE1.frame _ (.inl (by omega)) (offPipeTrap _ (by omega) (by omega))))
    exact eqU.trans e.empty
  have writerAliveE1 : (sampleAt r (k+(n0+27)) d).buffer.writer = true := by
    have eqW : (sampleAt r (k+(n0+27)) d).buffer.writer = (sampleAt r (k+n0) d).buffer.writer := by
      unfold sampleAt Pipes.sample Harness.Ring.writer; dsimp only
      have bd := baseLow d; have hlo : 0x212960 ≤ (Pipes.base d).toNat := by cases d <;> decide
      have h8 : (Pipes.base d + 8).toNat = (Pipes.base d).toNat + 8 :=
        Pipes.small_add (a := Pipes.base d) (i := 8) (by omega)
      exact congrArg (· != 0) (Pipes.word_congr fun j hj => by
        have ba := Pipes.small_add (a := Pipes.base d + 8) (i := j) (by omega)
        rw [show k + (n0 + 27) = k + n0 + 27 by omega]
        exact congrArg (fun o : Option UInt8 => o.getD 0)
          (flE1.frame _ (.inl (by omega)) (offPipeTrap _ (by omega) (by omega))))
    exact eqW.trans e.writerAlive
  let m1 := n0 + 251
  have h1Eq : (n0 + 27) + 224 = m1 := by omega
  obtain ⟨entD1, wD1, wtD1, flD1raw, rdiD1, rspD1, stRD1, copiedRD1⟩ :=
    dispatchParkedRead o
      (by
        rw [show k + (n0 + 27) = k + n0 + 27 by omega]
        refine ⟨ent1.dest, ⟨?_, ent1.stack.words⟩, ent1.low⟩
        rw [rspE1]
        exact stkE1.space (d := 25) 0x123ff48 (by decide) (by decide)) wE1 wireRE1
      (by simpa [Nat.add_assoc] using rdiE1)
      ⟨bankCurSlotBacked bankE1, curSlot_of_key reader ((flE1Eq 0x20d1f0 32 (by decide) (by decide)).trans e.roots.current)⟩
      (bankTfBacked bankE1) (bankProcTfWritable bankE1 reader)
      ⟨bankStateWritable bankE1 reader, by rw [stateAddr_eq_field reader]; exact (flE1Eq _ 32 (by rw [fieldNat _ (by decide)]; omega) (by rw [fieldNat _ (by decide)]; omega)).trans e.stateR⟩
      (by rw [show k + (n0 + 27) = k + n0 + 27 by omega, rspE1]; decide)
      ((tfE1 14 (by decide)).trans e.reqNr)
      ((tfE1 9 (by decide)).trans e.reqFd)
      ((tfE1 10 (by decide)).trans e.reqBuf)
      ((tfE1 11 (by decide)).trans e.reqCount)
      e.askedPos emptyE1 writerAliveE1
  have flD1 : Flow r (k+(n0+27)) (k+m1) (DispatchMask 0x123ff48 reader) := by
    rw [show k + (n0 + 27) = k + n0 + 27 by omega, rspE1] at flD1raw
    simpa [m1, Nat.add_assoc] using flD1raw
  have rspD1' : reg (stage r (k+m1)) 4 = 0x123ff48 := by
    rw [show k + (n0 + 27) = k + n0 + 27 by omega, rspE1] at rspD1
    simpa [m1, Nat.add_assoc] using rspD1
  have rdiD1' : reg (stage r (k+m1)) 7 = kstackTf := by simpa [m1, Nat.add_assoc] using rdiD1
  have offTablesD1 : ∀ x : Word, TableBytes c6iMetalLayout x → ¬ DispatchMask 0x123ff48 reader x := by
    rintro x hx (hs | hp)
    · have := hs.2; have := tableBytes_bounds hx; have : (0x123ff48 : Word).toNat = 0x123ff48 := rfl; omega
    · exact hp.offRemote (.inl hx)
  have bankD1 : Bank r (k+m1) := bankFlow bankE1 flD1 offTablesD1
  have highBankD1 : HighBank r (k+m1) := highBankE1.flow flD1 offTablesD1
  have flT1a : Flow r (k+n0) (k+m1) (fun x => TrapEntryMask x ∨ DispatchMask 0x123ff48 reader x) :=
    (by simpa [Nat.add_assoc] using flE1 : Flow r (k+n0) (k+(n0+27)) TrapEntryMask).join flD1
  have offOtherD1 (a0 : Word) (nb : Nat)
      (hlo : 0x20d1f0 ≤ a0.toNat) (hhi : a0.toNat + nb / 8 ≤ 0x210b10)
      (hdisj : a0.toNat + nb / 8 ≤ (tfBase reader).toNat ∨ (tfBase reader).toNat + 180 ≤ a0.toNat) :
      D r (k+m1) a0 nb = D r (k+n0) a0 nb := by
    apply memLoad_congr; intro j hj
    have ba := Pipes.small_add (a := a0) (i := j) (by omega)
    simp only [memByte, PhysicalMemory.read]
    exact congrArg (fun o : Option UInt8 => o.getD 0) (flT1a.frame _ (.inl (by omega)) (by
      rintro (ht | (hs | hp))
      · exact offProcTrap _ (by omega) (by omega) ht
      · have := hs.1; omega
      · have h1 := hp.1; have h2 := hp.2; omega))
  have slotDisj (s : Slot) (hne : s ≠ reader) (off nb : Nat) (hhi : off + nb / 8 ≤ 912) :
      (field s off).toNat + nb / 8 ≤ (tfBase reader).toNat ∨
      (tfBase reader).toNat + 180 ≤ (field s off).toNat := by
    have hf := fieldNat s (show off ≤ 912 by omega)
    have htf := tfBase_val reader
    have hneVal : s.val ≠ reader.val := fun eq => hne (Fin.ext eq)
    omega
  have rootsD1 : Roots r (k+m1) (some reader) := by
    refine ⟨(offOtherD1 0x20d1f0 32 (by decide) (by decide) (.inl (by have := tfBase_val reader; have : (0x20d1f0 : Word).toNat = 0x20d1f0 := rfl; omega))).trans e.roots.current,
      (offOtherD1 (field reader 728) 64 (by rw [fieldNat _ (by decide)]; omega) (by rw [fieldNat _ (by decide)]; omega)
        (.inr (by rw [fieldNat _ (by decide), tfBase_val]; omega))).trans e.roots.prev,
      (offOtherD1 (field 0 728) 64 (by rw [fieldNat _ (by decide)]; omega) (by rw [fieldNat _ (by decide)]; omega)
        (by rw [fieldNat _ (by decide), tfBase_val]; by_cases h0 : reader.val = 0 <;> omega)).trans e.roots.service⟩
  have ownerD1 : D r (k+m1) 0x20d1f8 32 = key oldFpu :=
    (offOtherD1 0x20d1f8 32 (by decide) (by decide) (.inl (by have := tfBase_val reader; have : (0x20d1f8 : Word).toNat = 0x20d1f8 := rfl; omega))).trans e.owner
  have crWD1 : D r (k+m1) (field writer 728) 64 = rootOf (some writer) :=
    (offOtherD1 _ 64 (by rw [fieldNat _ (by decide)]; omega) (by rw [fieldNat _ (by decide)]; omega)
      (slotDisj writer hNeSymm 728 64 (by decide))).trans e.crW
  have stateWD1 : D r (k+m1) (field writer 688) 32 = 1 :=
    (offOtherD1 _ 32 (by rw [fieldNat _ (by decide)]; omega) (by rw [fieldNat _ (by decide)]; omega)
      (slotDisj writer hNeSymm 688 32 (by decide))).trans e.stateW
  have othersD1 : ∀ s : Slot, s ≠ reader → s ≠ writer →
      D r (k+m1) (field s 688) 32 ≠ 1 ∧ D r (k+m1) (field s 688) 32 ≠ 2 := fun s h1 h2 => by
    rw [offOtherD1 _ 32 (by rw [fieldNat _ (by decide)]; omega) (by rw [fieldNat _ (by decide)]; omega)
      (slotDisj s h1 688 32 (by decide))]
    exact e.otherSlots s h1 h2
  have hereD1 : Here r (k+m1) (rootOf (some reader)) 0x201f30 :=
    ⟨by simpa [m1, Nat.add_assoc, rootOf] using entD1.dest, bankD1⟩
  have topD1 : Contains (M r (k+m1)) 0x123ff48 0x2070b2 := by
    have := entD1.stack.words.first
    rw [show k + (n0 + 27 + 224) = k + m1 by omega] at this
    rwa [rspD1'] at this
  obtain ⟨l1Abs, load1⟩ := scheduleAndLoad o hw hereD1 rspD1' room_kstack topD1 (by decide)
    rdiD1' dest_kstack rootsD1 ownerD1 crWD1 (turn1Plan reader writer hNe stateWD1 othersD1)
  obtain ⟨dL1, hdL1⟩ := Nat.exists_eq_add_of_le load1.trail.order
  let l1 := m1 + dL1
  have hl1Abs : l1Abs = k + l1 := by omega
  subst hl1Abs
  have jmp1 := syscallReturnJmp o load1.atEnd.dest
  have rspJ1 : reg (stage r (k+l1+1)) 4 = kstackTf :=
    (jmp1.regs 4).trans (load1.ptr.trans (by decide))
  have modeWD1 : D r (k+m1) (field writer 716) 32 = 0 :=
    (offOtherD1 _ 32 (by rw [fieldNat _ (by decide)]; omega) (by rw [fieldNat _ (by decide)]; omega)
      (slotDisj writer hNeSymm 716 32 (by decide))).trans e.modeW
  have raxJ1 : reg (stage r (k+l1+1)) 0 = 0 := by
    have hm : reg (stage r (k+l1)) 0 = _ := load1.mode
    rw [jmp1.regs 0, hm, modeWD1]; rfl
  have bankJ1 : Bank r (k+l1+1) := load1.atEnd.bank.same jmp1.below jmp1.high.ram
  have highBankL1 : HighBank r (k+l1) :=
    highBankD1.ofAgree fun x hx => load1.preserves.tables x hx.1 hx.2
  have highBankJ1 : HighBank r (k+l1+1) :=
    highBankL1.ofAgree fun x hx => jmp1.high.ram x (.inl hx)
  have keptT1 : KeptControls (stage r (k+n0)) (stage r (k+l1+1)) :=
    ((KeptControls.ofFixed flT1a.fixed).trans load1.trail.ctrl).trans (KeptControls.ofFixed jmp1.high.fixed)
  have hwJ1 : SysretHW (stage r (k+l1+1)) := sysretHWOfKept e.sysretHW keptT1
  have tfW_D1 (j : Nat) (hj : j < 22) : D r (k+m1) (row writer j) 64 = D r (k+n0) (row writer j) 64 :=
    offOtherD1 _ 64 (by rw [rowNat _ hj]; omega) (by rw [rowNat _ hj]; omega)
      (slotDisj writer hNeSymm (512 + 8 * j) 64 (by omega))
  have tfW_J1 (j : Nat) (hj : j < 22) :
      memLoad (r.state (k+l1+1)).cpu.external (kstackTf + num (8 * j)) 64 = D r (k+n0) (row writer j) 64 := by
    have h1 : D r (k+l1+1) (kstackTf + num (8 * j)) 64 = D r (k+l1) (kstackTf + num (8 * j)) 64 := by
      apply memLoad_congr; intro b hb
      have hk : kstackTf.toNat = 0x123ff50 := rfl
      have hpos : (kstackTf + num (8 * j)).toNat = 0x123ff50 + 8 * j := by
        unfold num; rw [Pipes.small_add (by omega), hk]
      have ba := Pipes.small_add (a := kstackTf + num (8 * j)) (i := b) (by omega)
      simp only [memByte, PhysicalMemory.read]
      rw [jmp1.below _ (by omega)]
    have h2 : D r (k+l1) (kstackTf + num (8 * j)) 64 = D r (k+m1) (row writer j) 64 := by
      have hi := load1.entryImage j hj
      simpa [plus, num] using hi
    exact (h1.trans h2).trans (tfW_D1 j hj)
  obtain ⟨land1, ripT1, rspT1, raxT1, _, _, rdxT1, rsiT1, rdiT1, _, _, _, _, _, _, _, _, _, rflT1, keptExit1⟩ :=
    trapExitSysretq o jmp1.dest rspJ1 raxJ1 (bankStackBacked bankJ1) hwJ1
      ((tfW_J1 18 (by decide)).trans e.writerCs)
      ((tfW_J1 21 (by decide)).trans e.writerSs)
      (by rw [tfW_J1 17 (by decide)]; exact e.writerRip)
  let t1 := l1 + 32
  have ht1Eq : k + l1 + 1 + 31 = k + t1 := by omega
  have offTablesNo : ∀ x : Word, TableBytes c6iMetalLayout x → ¬ NoMask x := fun _ _ h => h
  have bankT1 : Bank r (k+t1) := ht1Eq ▸ bankUserLanded bankJ1 land1 offTablesNo
  have highBankT1 : HighBank r (k+t1) := ht1Eq ▸ highBankJ1.userLanded land1 offTablesNo
  have offPriv : ∀ y, privateData y → y < 0x212960 ∨ 0x1200000 ≤ y := fun y hy => by
    rcases privateBounds hy with h1 | h2
    · exact .inr h1.1
    · exact .inl (by omega)
  have load1Priv : Trail r (k+m1) (k+l1) privateData :=
    load1.trail.widen fun y hy => by
      rcases possibleSchedule (room_kstack.weaken (by decide)) dest_kstack hy with hp | ⟨bad, _⟩
      · exact hp
      · cases bad
  have wL1 : Window r k l1 d := trailWindow load1Priv offPriv (by simpa [m1, Nat.add_assoc] using wD1)
  have wtL1 : Waits r k m1 l1 := trailWaits load1Priv offPriv (by simpa [m1, Nat.add_assoc] using wD1.frames)
  have wJ1 : Window r k (l1+1) d := wL1.move (t := l1+1) (by simpa [Nat.add_assoc] using jmp1.still)
  have wtJ1 : Waits r k l1 (l1+1) := Waits.plain wL1.frames (by simpa [Nat.add_assoc] using jmp1.still)
  have land1' : UserLanded r (k+(l1+1)) (k+t1) (c6iMetalLayout.slotPml4 writer) NoMask := by
    simpa [t1, rootOf, Nat.add_assoc] using land1
  have wT1 : Window r k t1 d := userLandedWindow land1' wJ1
  have wtT1 : Waits r k n0 t1 :=
    ((wtE1.trans (by simpa [m1, Nat.add_assoc] using wtD1)).trans wtL1).trans
      (wtJ1.trans (userLandedWaits land1' wJ1.frames))
  have quietT1 : ∀ j, k + n0 ≤ j → j < k + t1 → NoIssue r j := fun j h1 h2 => by
    have := wtT1.quiet (j - k) (by omega) (by omega)
    rwa [show k + (j - k) = j by omega] at this
  have hwT1 : SysretHW (stage r (k+t1)) := by
    rw [←ht1Eq]
    exact ⟨keptExit1.efer ▸ hwJ1.sce, keptExit1.ctrl.cr4 ▸ hwJ1.la57, keptExit1.ctrl.cr4 ▸ hwJ1.cet⟩
  have highT1 : High (M r (k+t1)) (M r (k+n0)) := by
    intro x hx
    have h1 : (M r (k+t1))[x]? = (M r (k+l1+1))[x]? := by
      rw [←ht1Eq]; exact land1.frame x (.inr hx) id
    have h2 : (M r (k+l1+1))[x]? = (M r (k+l1))[x]? := jmp1.high.ram x hx
    have h3 : (M r (k+l1))[x]? = (M r (k+m1))[x]? := load1.preserves.untouched rfl x hx
    have h4 : (M r (k+m1))[x]? = (M r (k+n0))[x]? := flT1a.frame x (.inr hx) (by
      rintro (ht | (hs | hp))
      · exact TrapEntryMask.offRemote ht hx
      · have := hs.2; have : (0x123ff48 : Word).toNat = 0x123ff48 := rfl
        rcases hx with htb | hhi
        · have := tableBytes_bounds htb; omega
        · omega
      · exact hp.offRemote hx)
    exact ((h1.trans h2).trans h3).trans h4
  have bulkT1 : ∀ x : Word, 0x20d020 ≤ x.toNat → x.toNat < 0x20d1f0 → (M r (k+t1))[x]? = (M r (k+n0))[x]? := by
    intro x h1 h2
    have h2' : (M r (k+t1))[x]? = (M r (k+l1+1))[x]? := by
      rw [←ht1Eq]; exact land1.frame x (.inl (by omega)) id
    have h3 : (M r (k+l1+1))[x]? = (M r (k+l1))[x]? := jmp1.below x (by omega)
    have h4 : (M r (k+l1))[x]? = (M r (k+m1))[x]? :=
      load1Priv.byte x (.inl (by omega)) (fun hp => by rcases privateBounds hp with ha | hb <;> omega)
    have h5 : (M r (k+m1))[x]? = (M r (k+n0))[x]? :=
      flT1a.frame x (.inl (by omega)) (by
        rintro ((ha | hb) | (hs | hp))
        · have := ha.1; omega
        · omega
        · have := hs.1; omega
        · have := hp.bounds; omega)
    exact ((h2'.trans h3).trans h4).trans h5
  have landed1 : Turn1Landed r k n0 t1 d :=
    ⟨by omega, land1'.covered, quietT1,
     by rw [←ht1Eq]; exact land1.cpl3,
     by rw [←ht1Eq]; exact land1.cr3,
     by rw [←ht1Eq, ripT1]; exact tfW_J1 17 (by decide),
     by rw [←ht1Eq, rspT1]; exact tfW_J1 20 (by decide),
     by rw [←ht1Eq, raxT1]; exact tfW_J1 14 (by decide),
     by rw [←ht1Eq, rdiT1]; exact tfW_J1 9 (by decide),
     by rw [←ht1Eq, rsiT1]; exact tfW_J1 10 (by decide),
     by rw [←ht1Eq, rdxT1]; exact tfW_J1 11 (by decide),
     by rw [←ht1Eq, rflT1]; dsimp only; rw [tfW_J1 19 (by decide)],
     by rw [←ht1Eq]; exact land1.flatCS,
     bankT1, highBankT1, wT1, wtT1, hwT1,
     ⟨l1 + 1, by omega, by simpa [Nat.add_assoc, rootOf] using jmp1.dest,
      by simpa [t1, Nat.add_assoc] using keptExit1⟩,
     highT1, bulkT1⟩
  let n1 := n1Of t1
  have g : PeerUserGap r k t1 n1 d liveW bufW askedW data := gap t1 landed1

  have bankN1 : Bank r (k+n1) :=
    ⟨fun x hx => by rw [g.lowKept x (by unfold schedulerByte at hx; omega)]; exact bankT1.live x hx,
     fun b hb => (bankT1.tables b hb).of_agree g.tablesKept⟩
  have highBankN1 : HighBank r (k+n1) := highBankT1.ofAgree g.tablesKept
  have keptToT1 : KeptControls (stage r (k+n0)) (stage r (k+t1)) :=
    keptT1.trans ⟨by rw [←ht1Eq]; exact keptExit1.ctrl, by rw [←ht1Eq]; exact keptExit1.efer⟩
  have keptToN1 : KeptControls (stage r (k+n0)) (stage r (k+n1)) := keptToT1.trans g.ctrl
  have mapN1 : Direct.Mapped r (k+n1) (c6iMetalLayout.slotPml4 writer) :=
    mappedOfCtrl e.mapped keptToN1.1 highBankN1 (rootOk (some writer))
  have hwN1 : SysretHW (stage r (k+n1)) := sysretHWOfKept e.sysretHW keptToN1
  have wN1 : Window r k n1 d := by
    have hd : (Pipes.slot r k n1 d).buffer.head = (Pipes.slot r k t1 d).buffer.head := by
      have hv := Pipes.headVal d; have bd := baseLow d
      exact congrArg UInt32.toNat (Pipes.word_congr fun j hj => by
        have ba := Pipes.small_add (a := Pipes.base d + 12) (i := j) (by omega)
        exact congrArg (fun o : Option UInt8 => o.getD 0) (g.lowKept _ (by omega)))
    have ar : Pipes.Area (M r (k+n1)) d := fun x hx => by
      have hbd := region_disjoint_low hx
      rw [g.lowKept x (by omega)]
      exact wT1.area x hx
    exact ⟨g.waits.frames, g.waits.live wT1.live, wT1.sync.move g.waits hd, ar⟩
  have wtToN1 : Waits r k n0 n1 := wtT1.trans g.waits
  have keepT1Low (a0 : Word) (hhi : a0.toNat < 0x1600000)
      (off : ¬ TrapEntryMask a0 ∧ ¬ DispatchMask 0x123ff48 reader a0 ∧ ¬ privateData a0.toNat) :
      (M r (k+n1))[a0]? = (M r (k+n0))[a0]? := by
    have h1 := g.lowKept a0 hhi
    have h2 : (M r (k+t1))[a0]? = (M r (k+l1+1))[a0]? := by
      rw [←ht1Eq]; exact land1.frame a0 (.inl hhi) id
    have h3 : (M r (k+l1+1))[a0]? = (M r (k+l1))[a0]? := jmp1.below a0 hhi
    have h4 : (M r (k+l1))[a0]? = (M r (k+m1))[a0]? := load1Priv.byte a0 (.inl hhi) off.2.2
    have h5 : (M r (k+m1))[a0]? = (M r (k+n0))[a0]? :=
      flT1a.frame a0 (.inl hhi) (fun hm => hm.elim off.1 off.2.1)
    exact (((h1.trans h2).trans h3).trans h4).trans h5
  have keepPipeN1 (x : Word) (h1 : 0x212960 ≤ x.toNat) (h2 : x.toNat < 0x62a980) :
      (M r (k+n1))[x]? = (M r (k+n0))[x]? :=
    keepT1Low x (by omega) ⟨fun hm => TrapEntryMask.offLow hm h2,
      fun hm => hm.elim (fun hs => by have := hs.1; omega) (fun hp => by have := hp.bounds; omega),
      fun hp => by rcases privateBounds hp with ha | hb <;> omega⟩
  have keepBulkN1 (x : Word) (h1 : 0x20d020 ≤ x.toNat) (h2 : x.toNat < 0x20d1f0) :
      (M r (k+n1))[x]? = (M r (k+n0))[x]? :=
    keepT1Low x (by omega) ⟨fun hm => hm.elim (fun hs => by have := hs.1; omega) (fun hu => by omega),
      fun hm => hm.elim (fun hs => by have := hs.1; omega) (fun hp => by have := hp.bounds; omega),
      fun hp => by rcases privateBounds hp with ha | hb <;> omega⟩
  have keepDescN1 (wr : Bool) (j : Nat) (hj : j < 4) :
      (M r (k+n1))[Pipes.descriptorAt d wr + BitVec.ofNat 64 j]? =
      (M r (k+n0))[Pipes.descriptorAt d wr + BitVec.ofNat 64 j]? := by
    have h1 := g.lowKept (Pipes.descriptorAt d wr + BitVec.ofNat 64 j)
      (by have := Pipes.descriptor_bound d wr; have := Pipes.small_add (a := Pipes.descriptorAt d wr) (i := j) (by omega); omega)
    have h2 : (M r (k+t1))[Pipes.descriptorAt d wr + BitVec.ofNat 64 j]? =
        (M r (k+l1+1))[Pipes.descriptorAt d wr + BitVec.ofNat 64 j]? := by
      have := Pipes.descriptor_bound d wr; have := Pipes.small_add (a := Pipes.descriptorAt d wr) (i := j) (by omega)
      rw [←ht1Eq]; exact land1.frame _ (.inl (by omega)) id
    have h3 : (M r (k+l1+1))[Pipes.descriptorAt d wr + BitVec.ofNat 64 j]? =
        (M r (k+l1))[Pipes.descriptorAt d wr + BitVec.ofNat 64 j]? := by
      have := Pipes.descriptor_bound d wr; have := Pipes.small_add (a := Pipes.descriptorAt d wr) (i := j) (by omega)
      exact jmp1.below _ (by omega)
    have h4 : (M r (k+l1))[Pipes.descriptorAt d wr + BitVec.ofNat 64 j]? =
        (M r (k+m1))[Pipes.descriptorAt d wr + BitVec.ofNat 64 j]? :=
      load1.preserves.descriptors (actor d wr) _ (descriptorAt_in_fds d wr j hj)
    have h5 : (M r (k+m1))[Pipes.descriptorAt d wr + BitVec.ofNat 64 j]? =
        (M r (k+n0))[Pipes.descriptorAt d wr + BitVec.ofNat 64 j]? := by
      have bd := Pipes.descriptor_bound d wr
      have ba := Pipes.small_add (a := Pipes.descriptorAt d wr) (i := j) (by omega)
      exact flT1a.frame _ (.inl (by omega)) (by
        rintro (ht | (hs | hp))
        · exact TrapEntryMask.offLow ht (by omega)
        · have := hs.1; omega
        · exact hp.offDescriptor d wr ⟨by omega, by omega⟩)
    exact (((h1.trans h2).trans h3).trans h4).trans h5
  have keepFileN1 (wr : Bool) (j : Nat) (hj : j < 24) :
      (M r (k+n1))[Pipes.openAt d wr + BitVec.ofNat 64 j]? =
      (M r (k+n0))[Pipes.openAt d wr + BitVec.ofNat 64 j]? := by
    have ho := openAt_in_files d wr j hj
    exact keepT1Low _ (by omega) ⟨fun hm => TrapEntryMask.offLow hm (by omega),
      fun hm => hm.elim (fun hs => by have := hs.1; omega) (fun hp => by have := hp.bounds; omega),
      fun hp => by rcases privateBounds hp with ha | hb <;> omega⟩
  have wireWN1 : PipeMapped (M r (k+n1)) d true :=
    mappedAgree e.wireW (keepDescN1 true) (keepFileN1 true) fun _ hj => by
      have hp := peerAt_bounds d true hj; exact keepPipeN1 _ hp.2.2.1 (by omega)
  have wireRN1 : PipeMapped (M r (k+n1)) d false :=
    mappedAgree e.wireR (keepDescN1 false) (keepFileN1 false) fun _ hj => by
      have hp := peerAt_bounds d false hj; exact keepPipeN1 _ hp.2.2.1 (by omega)
  have bulkRN1 : BulkRow reader (M r (k+n1)) := bulkRowAgree e.bulkR keepBulkN1
  have sparseRN1 : Sparse (homeOf reader) liveR (M r (k+n1)) :=
    sparseOfTables (keptTables highT1 e.sparseR) g.tablesKept
  have resRN1 : Resident (M r (k+n1)) reader bufR data.length := by
    intro j hj
    have hs := userByte_in_slot (who := reader) e.spanR hj
    rw [g.readerRamKept _ hs.1 hs.2, highT1 _ (.inr (userByte_bounds reader e.spanR hj).1)]
    exact e.resR j hj
  have userRspWrN1 : Writable (M r (k+n1)) userRspAddr 8 := by
    refine ⟨⟨e.userRspWr.lo, e.userRspWr.hi, fun j hj => ?_⟩, e.userRspWr.safe⟩
    have hu : userRspAddr.toNat = 0x62a980 := rfl
    have ba := Pipes.small_add (a := userRspAddr) (i := j) (by omega)
    rw [g.lowKept _ (by omega), show k + t1 = k + l1 + 1 + 31 by omega,
      land1.frame _ (.inl (by omega)) id, jmp1.below _ (by omega),
      load1Priv.byte _ (.inl (by omega)) (fun hp => by rcases privateBounds hp with ha | hb <;> omega)]
    exact flT1a.live _ (.inl (by omega)) (e.userRspWr.live j hj)
  have emptyN1 : used r (k+n1) d = 0 := by
    have eqU : used r (k+n1) d = used r (k+n0) d := by
      unfold used sampleAt Pipes.sample Harness.Ring.used; dsimp only
      have hcv := Pipes.countVal d; have bd := baseLow d; have hlo : 0x212960 ≤ (Pipes.base d).toNat := by cases d <;> decide
      exact congrArg UInt32.toNat (Pipes.word_congr fun j hj => by
        have ba := Pipes.small_add (a := Pipes.base d + 16) (i := j) (by omega)
        exact congrArg (fun o : Option UInt8 => o.getD 0) (keepPipeN1 _ (by omega) (by omega)))
    exact eqU.trans e.empty
  have readerAliveN1 : (sampleAt r (k+n1) d).buffer.reader = true := by
    have eqR : (sampleAt r (k+n1) d).buffer.reader = (sampleAt r (k+n0) d).buffer.reader := by
      unfold sampleAt Pipes.sample Harness.Ring.reader; dsimp only
      have bd := baseLow d; have hlo : 0x212960 ≤ (Pipes.base d).toNat := by cases d <;> decide
      have h4 : (Pipes.base d + 4).toNat = (Pipes.base d).toNat + 4 :=
        Pipes.small_add (a := Pipes.base d) (i := 4) (by omega)
      exact congrArg (· != 0) (Pipes.word_congr fun j hj => by
        have ba := Pipes.small_add (a := Pipes.base d + 4) (i := j) (by omega)
        exact congrArg (fun o : Option UInt8 => o.getD 0) (keepPipeN1 _ (by omega) (by omega)))
    exact eqR.trans e.readerAlive
  have eqFromL1 (a0 : Word) (nb : Nat) (hhi : a0.toNat + nb / 8 ≤ 0x1600000) :
      D r (k+n1) a0 nb = D r (k+l1) a0 nb := by
    apply memLoad_congr; intro j hj
    have ba := Pipes.small_add (a := a0) (i := j) (by omega)
    simp only [memByte, PhysicalMemory.read]
    rw [g.lowKept _ (by omega), show k + t1 = k + l1 + 1 + 31 by omega,
      land1.frame _ (.inl (by omega)) id, jmp1.below _ (by omega)]

  have load1FieldKeep (s : Slot) (off nb : Nat) (hlo : 512 ≤ off) (hhi : off + nb / 8 ≤ 912)
      (hNotMode : s ≠ writer ∨ off + nb / 8 ≤ 716 ∨ 720 ≤ off) :
      D r (k+l1) (field s off) nb = D r (k+m1) (field s off) nb := by
    apply load1.trail.read _ _ (by rw [fieldNat _ (by omega)]; omega)
    intro y hy hsw
    unfold area at hy; rw [fieldNat _ (by omega)] at hy
    rcases hsw with (pk | sw) | rl
    · rcases pk with ⟨hl, _⟩ | ⟨bad, _⟩
      · omega
      · cases bad
    · rcases sw with (st | ⟨_, own | ⟨s0, _, fx⟩⟩) | st | ⟨_, now⟩
      · unfold area at st; rw [room_kstack.downNat 48 (by decide)] at st; have := room_kstack.lo; omega
      · unfold area at own; have : (0x20d1f8 : Word).toNat = 0x20d1f8 := rfl; omega
      · unfold area at fx; rw [procNat] at fx
        by_cases hcmp : s0.val < s.val
        · omega
        · by_cases heq : s0.val = s.val <;> omega
      · unfold area at st; rw [room_kstack.downNat 48 (by decide)] at st; have := room_kstack.lo; omega
      · unfold area at now; have : (0x20d1f0 : Word).toNat = 0x20d1f0 := rfl; omega
    · rcases rl with dst | mode
      · unfold area at dst; have := dest_kstack.lo; have := room_kstack.lo; omega
      · unfold area at mode; rw [fieldNat writer (by decide)] at mode
        rcases hNotMode with hne | hle | hge
        · have : s.val ≠ writer.val := fun eq => hne (Fin.ext eq)
          omega
        · omega
        · omega
  have curN1 : D r (k+n1) 0x20d1f0 32 = key (some writer) :=
    (eqFromL1 0x20d1f0 32 (by decide)).trans load1.current
  have ownerN1 : D r (k+n1) 0x20d1f8 32 = key (some writer) :=
    (eqFromL1 0x20d1f8 32 (by decide)).trans load1.owner
  have stateWN1 : D r (k+n1) (field writer 688) 32 = 1 :=
    (eqFromL1 _ 32 (by rw [fieldNat _ (by decide)]; omega)).trans load1.runnable
  have stateRN1 : D r (k+n1) (field reader 688) 32 = 2 := by
    refine (eqFromL1 _ 32 (by rw [fieldNat _ (by decide)]; omega)).trans ?_
    refine (load1FieldKeep reader 688 32 (by decide) (by decide) (.inl hNe)).trans ?_
    rw [←stateAddr_eq_field reader]; simpa [m1, Nat.add_assoc] using stRD1
  have othersN1 : ∀ s : Slot, s ≠ writer → s ≠ reader →
      D r (k+n1) (field s 688) 32 ≠ 1 ∧ D r (k+n1) (field s 688) 32 ≠ 2 := fun s h1 h2 => by
    rw [eqFromL1 _ 32 (by rw [fieldNat _ (by decide)]; omega),
        load1FieldKeep s 688 32 (by decide) (by decide) (.inl h1)]
    exact othersD1 s h2 h1
  have rootsN1 : Roots r (k+n1) (some writer) := by
    refine ⟨curN1,
      (eqFromL1 _ 64 (by dsimp only [prevRootAddr, Option.elim]; rw [fieldNat _ (by decide)]; omega)).trans
        ((load1FieldKeep writer 728 64 (by decide) (by decide) (.inr (.inr (by decide)))).trans crWD1),
      (eqFromL1 _ 64 (by rw [fieldNat _ (by decide)]; omega)).trans
        ((load1FieldKeep 0 728 64 (by decide) (by decide) (.inr (.inr (by decide)))).trans rootsD1.service)⟩
  have crRN1 : D r (k+n1) (field reader 728) 64 = rootOf (some reader) :=
    (eqFromL1 _ 64 (by rw [fieldNat _ (by decide)]; omega)).trans
      ((load1FieldKeep reader 728 64 (by decide) (by decide) (.inl hNe)).trans rootsD1.prev)
  have modeRN1 : D r (k+n1) (field reader 716) 32 = 0 :=
    (eqFromL1 _ 32 (by rw [fieldNat _ (by decide)]; omega)).trans
      ((load1FieldKeep reader 716 32 (by decide) (by decide) (.inl hNe)).trans
        ((offOtherD1 _ 32 (by rw [fieldNat _ (by decide)]; omega) (by rw [fieldNat _ (by decide)]; omega)
          (.inr (by rw [fieldNat _ (by decide), tfBase_val]; omega))).trans e.modeR))
  have readerTfN1 (j : Nat) (hj : j < 22) :
      D r (k+n1) (row reader j) 64 = (entryTf r (k+n0))[j]'(by simp [entryTf]; exact hj) := by
    refine (eqFromL1 _ 64 (by rw [rowNat _ hj]; omega)).trans ?_
    refine (load1FieldKeep reader (512 + 8 * j) 64 (by omega) (by omega) (.inl hNe)).trans ?_
    change D r (k+m1) (row reader j) 64 = _
    rw [←tfWord_eq_row reader hj]
    have hcp : D r (k+m1) (tfWord reader j) 64 = D r (k+(n0+27)) (kstackTf + num (8 * j)) 64 := by
      simpa [m1, Nat.add_assoc] using copiedRD1 j hj
    exact hcp.trans (tfE1 j hj)

  obtain ⟨ent2, flE2, rdiE2, rspE2, wordsE2, _⟩ :=
    syscallEntry o g.reached userRspWrN1 (bankStackBacked bankN1)
  have bankE2 : Bank r (k+(n1+27)) := by
    rw [show k + (n1 + 27) = k + n1 + 27 by omega]; exact bankFlow bankN1 flE2 offTablesTrap
  have highBankE2 : HighBank r (k+(n1+27)) := by
    rw [show k + (n1 + 27) = k + n1 + 27 by omega]; exact highBankN1.flow flE2 offTablesTrap
  have mapE2 : Direct.Mapped r (k+(n1+27)) (c6iMetalLayout.slotPml4 writer) := by
    rw [show k + (n1 + 27) = k + n1 + 27 by omega]; exact flE2.mapped mapN1 offTablesTrap
  have wE2 : Window r k (n1+27) d :=
    flowWindowGeneral (by simpa [Nat.add_assoc] using flE2) offPipeTrap wN1
  have wtE2 : Waits r k n1 (n1+27) :=
    flowWaitsGeneral (by simpa [Nat.add_assoc] using flE2) offPipeTrap wN1.frames
  have flE2Eq (a0 : Word) (nb : Nat) (hlo : 0x20d1f0 ≤ a0.toNat) (hhi : a0.toNat + nb / 8 ≤ 0x210b10) :
      D r (k+(n1+27)) a0 nb = D r (k+n1) a0 nb := by
    apply memLoad_congr; intro j hj
    have ba := Pipes.small_add (a := a0) (i := j) (by omega)
    simp only [memByte, PhysicalMemory.read]
    rw [show k + (n1 + 27) = k + n1 + 27 by omega]
    exact congrArg (fun o : Option UInt8 => o.getD 0)
      (flE2.frame _ (.inl (by omega)) (offProcTrap _ (by omega) (by omega)))
  have wireWE2 : PipeMapped (M r (k+(n1+27))) d true := by
    refine mappedAgree wireWN1 (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_)
    · have ha := descriptorAt_in_fds d true j hj; unfold area at ha; rw [fieldNat _ (by decide)] at ha
      rw [show k + (n1 + 27) = k + n1 + 27 by omega]
      exact flE2.frame _ (.inl (by omega)) (offProcTrap _ (by omega) (by omega))
    · have ho := openAt_in_files d true j hj
      rw [show k + (n1 + 27) = k + n1 + 27 by omega]
      exact flE2.frame _ (.inl (by omega)) (fun hm => TrapEntryMask.offLow hm (by omega))
    · have hp := peerAt_bounds d true hj
      rw [show k + (n1 + 27) = k + n1 + 27 by omega]
      exact flE2.frame _ (.inl (by omega)) (fun hm => TrapEntryMask.offLow hm (by omega))
  have bulkWE2 : BulkRow writer (M r (k+(n1+27))) :=
    bulkRowAgree g.bulkW fun x h1 h2 => by
      rw [show k + (n1 + 27) = k + n1 + 27 by omega]
      exact flE2.frame x (.inl (by omega)) (fun hm => hm.elim (fun hs => by have := hs.1; omega) (fun hu => by omega))
  have sparseWE2 : Sparse (homeOf writer) liveW (M r (k+(n1+27))) :=
    sparseOfTables g.sparseW fun x hx => by
      rw [show k + (n1 + 27) = k + n1 + 27 by omega]
      exact flE2.frame x (.inr (.inl hx)) (offTablesTrap x hx)
  have srcBytesE2 : HoldsBytes (M r (k+(n1+27))) (userAt (homeOf writer) bufW) data := by
    intro j hj
    obtain ⟨hlo, hval⟩ := g.srcBytes j hj
    refine ⟨hlo, ?_⟩
    rw [show k + (n1 + 27) = k + n1 + 27 by omega,
      flE2.frame _ (.inr (.inr hlo)) (fun hm => TrapEntryMask.offRemote hm (.inr hlo))]
    exact hval
  have tfE2 (j : Nat) (hj : j < 22) :
      D r (k+(n1+27)) (kstackTf + num (8 * j)) 64 = (entryTf r (k+n1))[j]'(by simp [entryTf]; exact hj) := by
    have c := wordsGet wordsE2 (by simp [entryTf]; decide) (show j < (entryTf r (k+n1)).length by simp [entryTf]; exact hj)
    rw [show k + (n1 + 27) = k + n1 + 27 by omega]
    exact c.value
  have routeWE2 : decision r (k+(n1+27)) d true askedW = .copy data.length := by
    have hEqU : used r (k+(n1+27)) d = 0 := by
      have eqU : used r (k+(n1+27)) d = used r (k+n1) d := by
        unfold used sampleAt Pipes.sample Harness.Ring.used; dsimp only
        have hcv := Pipes.countVal d; have bd := baseLow d; have hlo : 0x212960 ≤ (Pipes.base d).toNat := by cases d <;> decide
        exact congrArg UInt32.toNat (Pipes.word_congr fun j hj => by
          have ba := Pipes.small_add (a := Pipes.base d + 16) (i := j) (by omega)
          rw [show k + (n1 + 27) = k + n1 + 27 by omega]
          exact congrArg (fun o : Option UInt8 => o.getD 0) (flE2.frame _ (.inl (by omega)) (offPipeTrap _ (by omega) (by omega))))
      exact eqU.trans emptyN1
    have hEqR : (sampleAt r (k+(n1+27)) d).buffer.reader = true := by
      have eqR : (sampleAt r (k+(n1+27)) d).buffer.reader = (sampleAt r (k+n1) d).buffer.reader := by
        unfold sampleAt Pipes.sample Harness.Ring.reader; dsimp only
        have bd := baseLow d; have hlo : 0x212960 ≤ (Pipes.base d).toNat := by cases d <;> decide
        have h4 : (Pipes.base d + 4).toNat = (Pipes.base d).toNat + 4 :=
          Pipes.small_add (a := Pipes.base d) (i := 4) (by omega)
        exact congrArg (· != 0) (Pipes.word_congr fun j hj => by
          have ba := Pipes.small_add (a := Pipes.base d + 4) (i := j) (by omega)
          rw [show k + (n1 + 27) = k + n1 + 27 by omega]
          exact congrArg (fun o : Option UInt8 => o.getD 0) (flE2.frame _ (.inl (by omega)) (offPipeTrap _ (by omega) (by omega))))
      exact eqR.trans readerAliveN1
    have hFit : (sampleAt r (k+(n1+27)) d).buffer.used + data.length ≤ 4096 := by
      change used r (k+(n1+27)) d + data.length ≤ 4096
      rw [hEqU, Nat.zero_add, ←g.askedLen]; exact amount_bound askedW
    unfold decision choose
    dsimp only
    simp only [↓reduceIte, hEqR, g.askedPos, g.askedLen, hFit]
  let uW := afterWrite (n1 + 27 + 156) (copyCost bufW data.length)
  let pub := logSend uW data.length
  let m2 := pub + 20
  obtain ⟨posLen, capLen, entD2, wD2, singW, flD2raw, rdiD2, rspD2, _, stWD2, _⟩ :=
    dispatchWriteComplete (data := data) o
      (by simpa [Nat.add_assoc] using ent2) wE2 wireWE2
      (by simpa [Nat.add_assoc] using rdiE2)
      ⟨bankCurSlotBacked bankE2, curSlot_of_key writer ((flE2Eq 0x20d1f0 32 (by decide) (by decide)).trans curN1)⟩
      (bankTfBacked bankE2) (bankProcTfWritable bankE2 writer)
      ⟨(bankStateWritable bankE2 writer).toBacked, by rw [stateAddr_eq_field writer]; exact (flE2Eq _ 32 (by rw [fieldNat _ (by decide)]; omega) (by rw [fieldNat _ (by decide)]; omega)).trans stateWN1⟩
      (by rw [show k + (n1 + 27) = k + n1 + 27 by omega, rspE2]; decide)
      ((tfE2 14 (by decide)).trans g.reqNr)
      ((tfE2 9 (by decide)).trans g.reqFd)
      ((tfE2 10 (by decide)).trans g.reqBuf)
      ((tfE2 11 (by decide)).trans g.reqCount)
      routeWE2 mapE2 bulkWE2 sparseWE2 g.spanW srcBytesE2
  have flD2 : Flow r (k+(n1+27)) (k+m2) (DispatchWriteMask 0x123ff48 writer d) := by
    rw [show k + (n1 + 27) = k + n1 + 27 by omega, rspE2] at flD2raw
    exact flD2raw
  have rspD2' : reg (stage r (k+m2)) 4 = 0x123ff48 := by
    rw [show k + (n1 + 27) = k + n1 + 27 by omega, rspE2] at rspD2; exact rspD2
  have offTablesD2 : ∀ x : Word, TableBytes c6iMetalLayout x → ¬ DispatchWriteMask 0x123ff48 writer d x := by
    rintro x hx ((hs | hp) | hr)
    · have := hs.2; have := tableBytes_bounds hx; have : (0x123ff48 : Word).toNat = 0x123ff48 := rfl; omega
    · exact hp.offRemote (.inl hx)
    · have := region_disjoint_low hr; have := tableBytes_bounds hx; omega
  have bankD2 : Bank r (k+m2) := bankFlow bankE2 flD2 offTablesD2
  have highBankD2 : HighBank r (k+m2) := highBankE2.flow flD2 offTablesD2
  have mapD2 : Direct.Mapped r (k+m2) (c6iMetalLayout.slotPml4 writer) := flD2.mapped mapE2 offTablesD2
  have flT2a : Flow r (k+n1) (k+m2) (fun x => TrapEntryMask x ∨ DispatchWriteMask 0x123ff48 writer d x) :=
    (by simpa [Nat.add_assoc] using flE2 : Flow r (k+n1) (k+(n1+27)) TrapEntryMask).join flD2
  have singWFull : Single r k n1 pub m2 (.send d data) := Single.prepend wtE2 singW
  obtain ⟨sentM2, takenM2, usedM2, peekM2⟩ := journalAfterSend wN1 emptyN1 singWFull wD2
  have offOtherD2 (a0 : Word) (nb : Nat)
      (hlo : 0x20d1f0 ≤ a0.toNat) (hhi : a0.toNat + nb / 8 ≤ 0x210b10)
      (hdisj : a0.toNat + nb / 8 ≤ (tfBase writer).toNat ∨ (tfBase writer).toNat + 180 ≤ a0.toNat) :
      D r (k+m2) a0 nb = D r (k+n1) a0 nb := by
    apply memLoad_congr; intro j hj
    have ba := Pipes.small_add (a := a0) (i := j) (by omega)
    simp only [memByte, PhysicalMemory.read]
    exact congrArg (fun o : Option UInt8 => o.getD 0) (flT2a.frame _ (.inl (by omega)) (by
      rintro (ht | ((hs | hp) | hr))
      · exact offProcTrap _ (by omega) (by omega) ht
      · have := hs.1; omega
      · have h1 := hp.1; have h2 := hp.2; omega
      · have := region_disjoint_low hr; omega))
  have slotDisjW (s : Slot) (hne : s ≠ writer) (off nb : Nat) (hhi : off + nb / 8 ≤ 912) :
      (field s off).toNat + nb / 8 ≤ (tfBase writer).toNat ∨
      (tfBase writer).toNat + 180 ≤ (field s off).toNat := by
    have hf := fieldNat s (show off ≤ 912 by omega)
    have htf := tfBase_val writer
    have hneVal : s.val ≠ writer.val := fun eq => hne (Fin.ext eq)
    omega
  have rootsD2 : Roots r (k+m2) (some writer) := by
    refine ⟨(offOtherD2 0x20d1f0 32 (by decide) (by decide) (.inl (by have := tfBase_val writer; have : (0x20d1f0 : Word).toNat = 0x20d1f0 := rfl; omega))).trans rootsN1.current,
      (offOtherD2 (field writer 728) 64 (by rw [fieldNat _ (by decide)]; omega) (by rw [fieldNat _ (by decide)]; omega)
        (.inr (by rw [fieldNat _ (by decide), tfBase_val]; omega))).trans rootsN1.prev,
      (offOtherD2 (field 0 728) 64 (by rw [fieldNat _ (by decide)]; omega) (by rw [fieldNat _ (by decide)]; omega)
        (by rw [fieldNat _ (by decide), tfBase_val]; by_cases h0 : writer.val = 0 <;> omega)).trans rootsN1.service⟩
  have ownerD2 : D r (k+m2) 0x20d1f8 32 = key (some writer) :=
    (offOtherD2 0x20d1f8 32 (by decide) (by decide) (.inl (by have := tfBase_val writer; have : (0x20d1f8 : Word).toNat = 0x20d1f8 := rfl; omega))).trans ownerN1
  have crRD2 : D r (k+m2) (field reader 728) 64 = rootOf (some reader) :=
    (offOtherD2 _ 64 (by rw [fieldNat _ (by decide)]; omega) (by rw [fieldNat _ (by decide)]; omega)
      (slotDisjW reader hNe 728 64 (by decide))).trans crRN1
  have stateRD2 : D r (k+m2) (field reader 688) 32 = 2 :=
    (offOtherD2 _ 32 (by rw [fieldNat _ (by decide)]; omega) (by rw [fieldNat _ (by decide)]; omega)
      (slotDisjW reader hNe 688 32 (by decide))).trans stateRN1
  have modeRD2 : D r (k+m2) (field reader 716) 32 = 0 :=
    (offOtherD2 _ 32 (by rw [fieldNat _ (by decide)]; omega) (by rw [fieldNat _ (by decide)]; omega)
      (slotDisjW reader hNe 716 32 (by decide))).trans modeRN1
  have othersD2 : ∀ s : Slot, s ≠ writer → s ≠ reader →
      D r (k+m2) (field s 688) 32 ≠ 1 ∧ D r (k+m2) (field s 688) 32 ≠ 2 := fun s h1 h2 => by
    rw [offOtherD2 _ 32 (by rw [fieldNat _ (by decide)]; omega) (by rw [fieldNat _ (by decide)]; omega)
      (slotDisjW s h1 688 32 (by decide))]
    exact othersN1 s h1 h2
  have readerTfD2 (j : Nat) (hj : j < 22) :
      D r (k+m2) (row reader j) 64 = (entryTf r (k+n0))[j]'(by simp [entryTf]; exact hj) :=
    (offOtherD2 _ 64 (by rw [fieldNat _ (by omega)]; omega) (by rw [fieldNat _ (by omega)]; omega)
      (slotDisjW reader hNe (512 + 8 * j) 64 (by omega))).trans (readerTfN1 j hj)
  have wireRD2 : PipeMapped (M r (k+m2)) d false := by
    refine mappedAgree wireRN1 (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_)
    · have ha := descriptorAt_in_fds d false j hj; unfold area at ha; rw [fieldNat _ (by decide)] at ha
      have bd := Pipes.descriptor_bound d false
      have ba := Pipes.small_add (a := Pipes.descriptorAt d false) (i := j) (by omega)
      exact flT2a.frame _ (.inl (by omega)) (by
        rintro (ht | ((hs | hp) | hr))
        · exact TrapEntryMask.offLow ht (by omega)
        · have := hs.1; omega
        · exact hp.offDescriptor d false ⟨by omega, by omega⟩
        · have := region_disjoint_low hr; omega)
    · have ho := openAt_in_files d false j hj
      exact flT2a.frame _ (.inl (by omega)) (by
        rintro (ht | ((hs | hp) | hr))
        · exact TrapEntryMask.offLow ht (by omega)
        · have := hs.1; omega
        · have := hp.bounds; omega
        · have := region_disjoint_low hr; omega)
    · have hpB := peerAt_bounds d false hj
      exact flT2a.frame _ (.inl (by omega)) (by
        rintro (ht | ((hs | hp) | hr))
        · exact TrapEntryMask.offLow ht (by omega)
        · have := hs.1; omega
        · have := hp.bounds; omega
        · rcases hr with hr1 | hr2 <;> omega)
  have bulkRD2 : BulkRow reader (M r (k+m2)) :=
    bulkRowAgree bulkRN1 fun x h1 h2 => flT2a.frame x (.inl (by omega)) (by
      rintro (ht | ((hs | hp) | hr))
      · exact ht.elim (fun ha => by have := ha.1; omega) (fun hb => by omega)
      · have := hs.1; omega
      · have := hp.bounds; omega
      · have := region_disjoint_low hr; omega)
  have offRemoteT2a : ∀ x : Word, remoteByte x → ¬ (TrapEntryMask x ∨ DispatchWriteMask 0x123ff48 writer d x) := by
    rintro x hx (ht | ((hs | hp) | hr))
    · exact TrapEntryMask.offRemote ht hx
    · have := hs.2; have : (0x123ff48 : Word).toNat = 0x123ff48 := rfl
      rcases hx with htb | hhi
      · have := tableBytes_bounds htb; omega
      · omega
    · exact hp.offRemote hx
    · have := region_disjoint_low hr
      rcases hx with htb | hhi
      · have := tableBytes_bounds htb; omega
      · omega
  have sparseRD2 : Sparse (homeOf reader) liveR (M r (k+m2)) :=
    sparseOfTables sparseRN1 fun x hx => flT2a.frame x (.inr (.inl hx)) (offRemoteT2a x (.inl hx))
  have resRD2 : Resident (M r (k+m2)) reader bufR data.length :=
    flowResident flT2a offRemoteT2a e.spanR resRN1
  have hNumNeBlock : num data.length ≠ Sched.block := by
    intro eq
    have h1 := congrArg BitVec.toNat eq
    have h2 : (num data.length).toNat = data.length := by
      unfold num; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h3 : Sched.block.toNat = 0x4000000000000000 := by decide
    omega
  have retryRootOk : IsRoot (retryRoot (some writer) (serviceSwitch r (k+m2) (some writer) reader)) := by
    unfold retryRoot; split
    · exact rootOk (some 0)
    · exact rootOk (some writer)
  have cb2 : RetryAt r (k+m2) (some writer) reader (num data.length) (RetryPost r k d bufR data) :=
    readRetryCallback o wD2 wireRD2 highBankD2 mapD2 bulkRD2 sparseRD2 e.spanR resRD2
      ((readerTfD2 14 (by decide)).trans e.reqNr)
      ((readerTfD2 9 (by decide)).trans e.reqFd)
      ((readerTfD2 10 (by decide)).trans e.reqBuf)
      ((readerTfD2 11 (by decide)).trans e.reqCount)
      posLen capLen e.askedPos e.askedFit usedM2 peekM2 retryRootOk
  have plan2 : Plan r (k+m2) (some writer) (rrDist writer reader) reader (some (num data.length))
      (RetryPost r k d bufR data) := by
    refine ⟨rrDist_lt writer reader, rrDist_hit writer reader hNeSymm, ?_, stateRD2, hNumNeBlock, cb2⟩
    intro j hj
    obtain ⟨nw, nr⟩ := rrDist_miss writer reader hNeSymm j hj
    have hs := othersD2 (candidate (some writer) j) nw nr
    exact ⟨hs.1, fun blk => absurd blk hs.2⟩
  have hereD2 : Here r (k+m2) (rootOf (some writer)) 0x201f30 := ⟨entD2.dest, bankD2⟩
  have topD2 : Contains (M r (k+m2)) 0x123ff48 0x2070b2 := by
    have := entD2.stack.words.first; rwa [rspD2'] at this
  obtain ⟨l2Abs, load2⟩ := scheduleAndLoad o hw hereD2 rspD2' room_kstack topD2 (by decide)
    rdiD2 dest_kstack rootsD2 ownerD2 crRD2 plan2
  obtain ⟨dL2, hdL2⟩ := Nat.exists_eq_add_of_le load2.trail.order
  let l2 := m2 + dL2
  have hl2Abs : l2Abs = k + l2 := by omega
  subst hl2Abs
  obtain ⟨u1, u2, hU1lo, hU12, hU2hi, trPre, ⟨rm1, rm2, retCut, hu1Eq, hu2Eq, hRm1Ret, hRetRm2, wRm2, singTake, bytesRm2, outRm2⟩, trPost⟩ :=
    load2.retry rfl
  have jmp2 := syscallReturnJmp o load2.atEnd.dest
  have rspJ2 : reg (stage r (k+l2+1)) 4 = kstackTf :=
    (jmp2.regs 4).trans (load2.ptr.trans (by decide))
  have raxJ2 : reg (stage r (k+l2+1)) 0 = 0 := by
    have hm : reg (stage r (k+l2)) 0 = _ := load2.mode
    rw [jmp2.regs 0, hm, modeRD2]; rfl
  have bankJ2 : Bank r (k+l2+1) := load2.atEnd.bank.same jmp2.below jmp2.high.ram
  have keptT2 : KeptControls (stage r (k+n1)) (stage r (k+l2+1)) :=
    ((KeptControls.ofFixed flT2a.fixed).trans load2.trail.ctrl).trans (KeptControls.ofFixed jmp2.high.fixed)
  have hwJ2 : SysretHW (stage r (k+l2+1)) := sysretHWOfKept hwN1 keptT2
  have tfR_J2 (j : Nat) (hj : j < 22) :
      memLoad (r.state (k+l2+1)).cpu.external (kstackTf + num (8 * j)) 64 =
      if j = 14 then num data.length else (entryTf r (k+n0))[j]'(by simp [entryTf]; exact hj) := by
    have h1 : D r (k+l2+1) (kstackTf + num (8 * j)) 64 = D r (k+l2) (kstackTf + num (8 * j)) 64 := by
      apply memLoad_congr; intro b hb
      have hk : kstackTf.toNat = 0x123ff50 := rfl
      have hpos : (kstackTf + num (8 * j)).toNat = 0x123ff50 + 8 * j := by
        unfold num; rw [Pipes.small_add (by omega), hk]
      have ba := Pipes.small_add (a := kstackTf + num (8 * j)) (i := b) (by omega)
      simp only [memByte, PhysicalMemory.read]
      rw [jmp2.below _ (by omega)]
    have h2 : D r (k+l2) (kstackTf + num (8 * j)) 64 =
        if j = 14 then num data.length else D r (k+m2) (row reader j) 64 := by
      have hi := load2.entryImage j hj
      simpa [plus, num] using hi
    change D r (k+l2+1) (kstackTf + num (8 * j)) 64 = _
    rw [h1, h2]
    split
    · rfl
    · exact readerTfD2 j hj
  obtain ⟨land2, ripT2, rspT2, raxT2, rbxT2, _, rdxT2, rsiT2, rdiT2, rbpT2, r8T2, r9T2, r10T2, _, r12T2, r13T2, r14T2, r15T2, _, _⟩ :=
    trapExitSysretq o jmp2.dest rspJ2 raxJ2 (bankStackBacked bankJ2) hwJ2
      (by rw [tfR_J2 18 (by decide)]; rfl)
      (by rw [tfR_J2 21 (by decide)]; rfl)
      (by rw [tfR_J2 17 (by decide)]; exact e.readerRip)
  let t2 := l2 + 32
  have ht2Eq : k + l2 + 1 + 31 = k + t2 := by omega

  have bytesL2 : HoldsBytes (M r (k+l2)) (userAt (homeOf reader) bufR) data :=
    trailHoldsBytes trPost (fun y hy => by rcases privateBounds hy with h1 | h2 <;> omega) bytesRm2
  have bytesJ2 : HoldsBytes (M r (k+l2+1)) (userAt (homeOf reader) bufR) data := by
    intro j hj
    obtain ⟨hlo, hval⟩ := bytesL2 j hj
    exact ⟨hlo, (jmp2.high.ram _ (.inr hlo)).trans hval⟩
  have bytesT2 : HoldsBytes (M r (k+t2)) (userAt (homeOf reader) bufR) data :=
    ht2Eq ▸ userLandedHoldsBytes land2 bytesJ2
  have readerRamOut : ∀ x : Word,
      (c6iMetalLayout.slotBase reader).toNat ≤ x.toNat →
      x.toNat < (c6iMetalLayout.slotBase reader).toNat + c6iMetalLayout.slotSize reader →
      (∀ j < data.length, x ≠ userByte reader bufR j) →
      (M r (k+t2))[x]? = (M r (k+n0))[x]? := by
    intro x hlo hhi hne
    have h232 : 2^32 ≤ (c6iMetalLayout.slotBase reader).toNat :=
      (by decide +kernel : ∀ s : Slot, 2^32 ≤ (c6iMetalLayout.slotBase s).toNat) reader
    have h1 : (M r (k+t2))[x]? = (M r (k+l2+1))[x]? := by
      rw [←ht2Eq]; exact land2.frame x (.inr (.inr (by omega))) id
    have h2 : (M r (k+l2+1))[x]? = (M r (k+l2))[x]? := jmp2.high.ram x (.inr (by omega))
    have h3 : (M r (k+l2))[x]? = (M r u2)[x]? :=
      trPost.byte x (.inr (.inr (by omega))) (fun hy => by rcases privateBounds hy with ha | hb <;> omega)
    have h4 : (M r u2)[x]? = (M r u1)[x]? := outRm2 x hlo hhi hne
    have h5 : (M r u1)[x]? = (M r (k+m2))[x]? :=
      trPre.byte x (.inr (.inr (by omega))) (fun hy => by have := hy.2; omega)
    have h6 : (M r (k+m2))[x]? = (M r (k+n1))[x]? :=
      flT2a.frame x (.inr (.inr (by omega))) (offRemoteT2a x (.inr (by omega)))
    have h7 : (M r (k+n1))[x]? = (M r (k+t1))[x]? := g.readerRamKept x hlo hhi
    have h8 : (M r (k+t1))[x]? = (M r (k+n0))[x]? := highT1 x (.inr (by omega))
    exact ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8
  have offStack2 : ∀ y, stackByte y → y < 0x212960 ∨ 0x1200000 ≤ y := fun _ h => .inr h.1
  have trPre' : Trail r (k+m2) (k+rm1) stackByte := hu1Eq ▸ trPre
  have wtPre2 : Waits r k m2 rm1 := trailWaits trPre' offStack2 wD2.frames
  have wRm1 : Window r k rm1 d := trailWindow trPre' offStack2 wD2
  have trPost' : Trail r (k+rm2) (k+l2) privateData := hu2Eq ▸ trPost
  have wtPost2 : Waits r k rm2 l2 := trailWaits trPost' offPriv wRm2.frames
  have wL2 : Window r k l2 d := trailWindow trPost' offPriv wRm2
  have wJ2 : Window r k (l2+1) d := wL2.move (t := l2+1) (by simpa [Nat.add_assoc] using jmp2.still)
  have wtJ2 : Waits r k l2 (l2+1) := Waits.plain wL2.frames (by simpa [Nat.add_assoc] using jmp2.still)
  have land2' : UserLanded r (k+(l2+1)) (k+t2) (c6iMetalLayout.slotPml4 reader) NoMask := by
    simpa [t2, rootOf, Nat.add_assoc] using land2
  have wT2 : Window r k t2 d := userLandedWindow land2' wJ2
  have wtTail2 : Waits r k rm2 t2 :=
    (wtPost2.trans wtJ2).trans (userLandedWaits land2' wJ2.frames)
  have singTakeFull : Single r k m2 retCut t2 (.take d data) :=
    ⟨(Single.prepend wtPre2 singTake).event, singTake.tail.trans wtTail2⟩
  have hBalM2 : taken r k m2 d ++ data = sent r k m2 d := by
    rw [takenM2, sentM2, journalEmpty wN1 emptyN1]
  obtain ⟨sentT2, takenT2, _, usedT2⟩ := journalAfterTake hBalM2 singTakeFull wT2
  have hSentFinal : sent r k t2 d = sent r k n0 d ++ data := by
    rw [sentT2, sentM2]; exact congrArg (· ++ data) (congrArg Pipes.Journal.sent (wtToN1.same d))
  have hTakenFinal : taken r k t2 d = taken r k n0 d ++ data := by
    rw [takenT2, takenM2]; exact congrArg (· ++ data) (congrArg Pipes.Journal.taken (wtToN1.same d))
  have quietAll : ∀ j, k + n0 ≤ j → j < k + t2 → NoIssue r j := by
    intro j hlo hhi
    by_cases h1 : j < k + t1
    · exact quietT1 j hlo h1
    · by_cases h2 : j < k + n1
      · exact g.quiet j (by omega) h2
      · by_cases h3 : j < k + m2
        · exact flT2a.quiet j (by omega) h3
        · by_cases h4 : j < k + l2
          · exact load2.trail.quiet j (by omega) h4
          · by_cases h5 : j < k + (l2 + 1)
            · have hj : j = k + l2 := by omega
              subst hj; exact jmp2.quiet
            · exact land2'.quiet j (by omega) hhi
  have hPubGe : n1 ≤ pub := by
    have := singWFull.event.order; exact this
  have hPubLtRet : pub < retCut := by
    have : pub < m2 := by unfold m2; omega
    have : m2 ≤ rm1 := Nat.le_of_add_le_add_left trPre'.order
    omega
  have hRetLtT2 : retCut < t2 := by
    have : rm2 ≤ l2 := Nat.le_of_add_le_add_left trPost'.order
    omega
  have stepEff : ∀ i, n0 ≤ i → i < t2 →
      Pipes.Changes r k i (if i = pub then .send d data else if i = retCut then .take d data else .idle) := by
    intro i hlo hhi
    by_cases h1 : i < n1
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact (wtToN1.idle i hlo h1).changes
    · by_cases h2 : i < pub
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact (singWFull.event.pending i (by omega) h2).changes
      · by_cases h3 : i = pub
        · subst h3; rw [ite_eq_left rfl]; exact singWFull.event.effect
        · by_cases h4 : i < m2
          · rw [ite_eq_right h3, ite_eq_right (by omega)]
            exact (singWFull.tail.idle i (by omega) h4).changes
          · by_cases h5 : i < retCut
            · rw [ite_eq_right h3, ite_eq_right (by omega)]
              exact (singTakeFull.event.pending i (by omega) h5).changes
            · by_cases h6 : i = retCut
              · subst h6; rw [ite_eq_right h3, ite_eq_left rfl]; exact singTakeFull.event.effect
              · rw [ite_eq_right h3, ite_eq_right h6]
                exact (singTakeFull.tail.idle i (by omega) hhi).changes
  refine ⟨t1, pub, retCut, t2,
    ⟨landed1.order, g.order, hPubGe, hPubLtRet, hRetLtT2⟩, land2'.covered, quietAll,
    by rw [←ht2Eq]; exact land2.cpl3,
    by rw [←ht2Eq]; exact land2.cr3,
    by rw [←ht2Eq, ripT2]; exact tfR_J2 17 (by decide),
    by rw [←ht2Eq, rspT2]; exact tfR_J2 20 (by decide),
    by rw [←ht2Eq, raxT2]; exact tfR_J2 14 (by decide),
    by rw [←ht2Eq, rdxT2]; exact tfR_J2 11 (by decide),
    by rw [←ht2Eq, rbxT2]; exact tfR_J2 13 (by decide),
    by rw [←ht2Eq, rbpT2]; exact tfR_J2 8 (by decide),
    by rw [←ht2Eq, rsiT2]; exact tfR_J2 10 (by decide),
    by rw [←ht2Eq, rdiT2]; exact tfR_J2 9 (by decide),
    by rw [←ht2Eq, r8T2]; exact tfR_J2 7 (by decide),
    by rw [←ht2Eq, r9T2]; exact tfR_J2 6 (by decide),
    by rw [←ht2Eq, r10T2]; exact tfR_J2 5 (by decide),
    by rw [←ht2Eq, r12T2]; exact tfR_J2 3 (by decide),
    by rw [←ht2Eq, r13T2]; exact tfR_J2 2 (by decide),
    by rw [←ht2Eq, r14T2]; exact tfR_J2 1 (by decide),
    by rw [←ht2Eq, r15T2]; exact tfR_J2 0 (by decide),
    by rw [←ht2Eq]; exact land2.flatCS,
    posLen, capLen, bytesT2, readerRamOut, wT2, hSentFinal, hTakenFinal, usedT2, stepEff⟩

theorem scheduledPipeExchange {n0 : Nat} {oldFpu : Option Slot}
    {liveR liveW : Present} {bufR askedR bufW askedW : Word} {data : List UInt8}
    (o : Ordinary r) (hw : Hardware r)
    (e : ExchangeEntry r k n0 d oldFpu liveR bufR askedR data.length)
    (gap : ∀ t1, Turn1Landed r k n0 t1 d →
      ∃ n1, PeerUserGap r k t1 n1 d liveW bufW askedW data) :
    ∃ t1 n1 pub retCut t2,
      ExchangeResult r k n0 t1 n1 pub retCut t2 d bufR data := by
  classical
  let n1Of (t1 : Nat) : Nat :=
    if h : Turn1Landed r k n0 t1 d then Classical.choose (gap t1 h) else t1
  have hgap : ∀ t1, Turn1Landed r k n0 t1 d →
      PeerUserGap r k t1 (n1Of t1) d liveW bufW askedW data := by
    intro t1 h
    simpa [n1Of, h] using Classical.choose_spec (gap t1 h)
  obtain ⟨t1, pub, retCut, t2, res⟩ := scheduledPipeExchangeWith o hw e n1Of hgap
  exact ⟨t1, n1Of t1, pub, retCut, t2, res⟩

structure UserSyscallSite (r : KernelRun) (k : Nat) : Prop where
  lstar : (stage r k).IA32_LSTAR = 0x207070
  fred : (stage r k).CR4.FRED = 0
  lam : Prelude.ReportsCPUFeature (binding r k).processor (stage r k) CPUID_LAM_Encoding false
  fetchModel : ∃ (m : letI := binding r k; MemoryModel Uart.Bus),
    (letI := binding r k; letI := m; ReadyToStep (stage r k)) ∧
    (letI := binding r k; letI := m; BytesAt (stage r k) (stage r k).RIP [0x0f, 0x05]) ∧
    (stage r k).RIP.toNat + 2 ≤ m.limit

private theorem maskSysretSyscall_tf_rf (rf fmask : Word) :
    let r1 := BitVec.or (BitVec.and (maskRflags rf) 0x00000000003C7FD7#64) 2#64
    let r2 := BitVec.or (BitVec.and r1 (BitVec.not fmask)) 2#64
    r2.extractLsb' 8 1 = 0#1 ∧ r2.extractLsb' 16 1 = 0#1 := by
  dsimp only
  unfold maskRflags
  constructor <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp)

private theorem rpl_setRPL_zero (sel : BitVec 16) :
    X86.Runtime.Unsigned (Segment_Selector.RPL (Segment_Selector.setRPL sel 0#2)) = 0 := by
  have h : Segment_Selector.RPL (Segment_Selector.setRPL sel 0#2) = 0#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Segment_Selector.RPL, Segment_Selector.setRPL, x86_runtime,
      BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_zero]
    rw [getLsbD_setSlice _ _ _ _ _ (by omega)]
    simp; intros; omega
  rw [h]; rfl

theorem contiguousPipeExchange {n0 : Nat} {oldFpu : Option Slot}
    {liveR liveW : Present} {bufR askedR bufW askedW : Word} {data : List UInt8}
    (o : Ordinary r) (hw : Hardware r)
    (e : ExchangeEntry r k n0 d oldFpu liveR bufR askedR data.length)
    (bulkW0 : BulkRow (actor d true) (M r (k+n0)))
    (sparseW0 : Sparse (homeOf (actor d true)) liveW (M r (k+n0)))
    (spanW : Span liveW bufW.toNat data.length)
    (srcBytes0 : HoldsBytes (M r (k+n0)) (userAt (homeOf (actor d true)) bufW) data)
    (writerNr : D r (k+n0) (row (actor d true) 14) 64 = 1)
    (writerFd : D r (k+n0) (row (actor d true) 9) 64 = num (fd d true).val)
    (writerBuf : D r (k+n0) (row (actor d true) 10) 64 = bufW)
    (writerCnt : D r (k+n0) (row (actor d true) 11) 64 = askedW)
    (askedWPos : askedW ≠ 0)
    (askedWLen : amount askedW = data.length)
    (userCall : ∀ t1, Turn1Landed r k n0 t1 d → UserSyscallSite r (k+t1)) :
    ∃ t1 pub retCut t2,
      ExchangeResult r k n0 t1 (t1 + 1) pub retCut t2 d bufR data := by
  let reader := actor d false
  let writer := actor d true
  refine scheduledPipeExchangeWith (liveW := liveW) (bufW := bufW) (askedW := askedW) o hw e (· + 1) ?_
  intro t1 L
  obtain ⟨p1, hp1Eq, hPre, hKeptPre⟩ := L.preExit
  have site := userCall t1 L
  obtain ⟨m, hReady, hCode, hLim⟩ := site.fetchModel
  have hPreAct : @Active (binding r (k+p1)) (c6iMetalLayout.slotPml4 writer) (stage r (k+p1)) := by
    letI := binding r (k+p1)
    exact hPre.ready
  have hCr0 : Prelude.SupportedIntegerCR0 (stage r (k+t1)).CR0 :=
    hKeptPre.ctrl.cr0 ▸ @Active.cr0 (binding r (k+p1)) _ _ hPreAct
  have hCr4 : Prelude.SupportedIntegerCR4 (stage r (k+t1)).CR4 :=
    hKeptPre.ctrl.cr4 ▸ @Active.cr4 (binding r (k+p1)) _ _ hPreAct
  obtain ⟨quiet1, coverNext, cpl0, rip0, cr3_1, _, _, regs1, frame1, _, flatCS1, segs1, csSel1, rfl1, kept1⟩ :=
    userSyscallStep o L.covered m hReady L.cpl3 L.sysretHW.sce site.fred L.sysretHW.cet
      (supportedIntegerCR0_extractLsb_pe hCr0) (supportedIntegerCR0_extractLsb_pg hCr0)
      (supportedIntegerCR4_extractLsb_pae hCr4) (supportedIntegerCR4_extractLsb_la57 hCr4)
      site.lam site.lstar hCode hLim
  have keptAll : TrapKept (stage r (k+p1)) (stage r (k+t1+1)) := hKeptPre.trans kept1
  have hTfRf := maskSysretSyscall_tf_rf (D r (k+n0) (row writer 19) 64) (stage r (k+t1)).IA32_FMASK
  have hRflEq : (stage r (k+t1+1)).RFLAGS =
      BitVec.or (BitVec.and (BitVec.or (BitVec.and (maskRflags (D r (k+n0) (row writer 19) 64))
        0x00000000003C7FD7#64) 2#64) (BitVec.not (stage r (k+t1)).IA32_FMASK)) 2#64 := by
    rw [rfl1, L.rflags]
  have hActNext : @Active (binding r (k+t1+1)) (c6iMetalLayout.slotPml4 writer) (stage r (k+t1+1)) := by
    letI := binding r (k+p1)
    have c := keptAll.ctrl
    have hTables : LowTables (TableBytes c6iMetalLayout) (c6iMetalLayout.slotPml4 writer) ceiling (stage r (k+t1+1)).external.ram := by
      rw [stage_ram]
      exact (L.bank.tables _ (rootOk (some writer))).of_agree fun x hx => frame1 x (.inr (.inl hx))
    have hExec : Prelude.ExecutionReady (stage r (k+t1+1)) :=
      ⟨keptAll.event.trans hPreAct.running.event,
       keptAll.active.trans hPreAct.running.active,
       keptAll.sti.trans hPreAct.running.sti,
       keptAll.movss.trans hPreAct.running.movss,
       keptAll.singleStep.trans hPreAct.running.singleStep,
       keptAll.taskSwitch.trans hPreAct.running.taskSwitch,
       keptAll.breakpoint.trans hPreAct.running.breakpoint,
       keptAll.busLock.trans hPreAct.running.busLock,
       ⟨by change (stage r (k+t1+1)).RFLAGS.extractLsb' 8 1 = 0#1; rw [hRflEq]; exact hTfRf.1⟩,
       ⟨by change (stage r (k+t1+1)).RFLAGS.extractLsb' 16 1 = 0#1; rw [hRflEq]; exact hTfRf.2⟩,
       keptAll.repeatClear.trans hPreAct.running.repeatClear,
       keptAll.msr.trans hPreAct.running.msr⟩
    have hBase : @Active (binding r (k+p1)) (c6iMetalLayout.slotPml4 writer) (stage r (k+t1+1)) :=
      ⟨⟨flatCS1, keptAll.efer ▸ hPreAct.cpu.efer, c.cr4 ▸ hPreAct.cpu.cr4,
        keptAll.dr7 ▸ hPreAct.cpu.debug, keptAll.aet ▸ hPreAct.cpu.aet⟩,
       hExec, hPreAct.decoder.of_sameControls c, cpl0,
       by rw [csSel1]; exact rpl_setRPL_zero _,
       segs1.1, segs1.2.1, segs1.2.2.1, segs1.2.2.2.1, segs1.2.2.2.2,
       keptAll.ds ▸ hPreAct.dsCode, keptAll.ds ▸ hPreAct.dsData,
       cr3_1.trans L.cr3, hPreAct.kernelRoot, hPreAct.aligned, hPreAct.rootBound,
       c.cr0 ▸ hPreAct.cr0, c.cr4 ▸ hPreAct.cr4, c.cr4 ▸ hPreAct.pks,
       hPreAct.maxPA, smrrUnblocked_of_sameControls c hPreAct.smrr,
       writeBackMemoryType_of_sameControls c hPreAct.memoryType,
       hPreAct.lam.imp fun _ => reportsCPUFeature_of_sameControls c,
       hPreAct.lass.imp fun _ => reportsCPUFeature_of_sameControls c,
       c.cr4 ▸ hPreAct.lamSup, c.cr4 ▸ hPreAct.lassOff, hTables⟩
    exact Active.rebind (k := k+p1) hBase
  have hReached : Reached r (k+(t1+1)) (c6iMetalLayout.slotPml4 writer) 0x207070 := by
    rw [show k + (t1 + 1) = k + t1 + 1 by omega]
    letI := binding r (k+t1+1)
    have covered := coverNext L.covered
    exact ⟨hActNext, rip0, by rw [stage_ram]; exact image o.booted.confinement r _ covered,
      covered⟩
  have hWaits : Waits r k t1 (t1+1) := by
    have stat : ∀ e, Pipes.Stationary r (k+t1) e :=
      stationaryOfPipeEq fun x _ h2 => frame1 x (.inl (by omega))
    exact (Waits.refl L.window.frames).add (.of_all L.window.frames stat) quiet1
  exact ⟨Nat.le_succ t1, hReached,
    fun j h1 h2 => by rw [show j = k + t1 by omega]; exact quiet1,
    fun x hx => by rw [show k + (t1 + 1) = k + t1 + 1 by omega]; exact frame1 x (.inl hx),
    fun x hx => by rw [show k + (t1 + 1) = k + t1 + 1 by omega]; exact frame1 x (.inr (.inl hx)),
    fun x hlo _ => by
      have h232 : 2^32 ≤ (c6iMetalLayout.slotBase (actor d false)).toNat :=
        (by decide +kernel : ∀ s : Slot, 2^32 ≤ (c6iMetalLayout.slotBase s).toNat) (actor d false)
      rw [show k + (t1 + 1) = k + t1 + 1 by omega]; exact frame1 x (.inr (.inr (by omega))),
    hWaits,
    ⟨by rw [show k + (t1 + 1) = k + t1 + 1 by omega]; exact kept1.ctrl,
     by rw [show k + (t1 + 1) = k + t1 + 1 by omega]; exact kept1.efer⟩,
    bulkRowAgree (bulkRowAgree bulkW0 (fun x h1 h2 => L.bulkPreserved x h1 h2))
      (fun x _ h2 => by rw [show k + (t1 + 1) = k + t1 + 1 by omega]; exact frame1 x (.inl (by omega))),
    sparseOfTables (keptTables L.highPreserved sparseW0)
      (fun x hx => by rw [show k + (t1 + 1) = k + t1 + 1 by omega]; exact frame1 x (.inr (.inl hx))),
    spanW,
    fun j hj => by
      obtain ⟨hlo, hval⟩ := srcBytes0 j hj
      refine ⟨hlo, ?_⟩
      rw [show k + (t1 + 1) = k + t1 + 1 by omega, frame1 _ (.inr (.inr hlo)), L.highPreserved _ (.inr hlo)]
      exact hval,
    by rw [show k + (t1 + 1) = k + t1 + 1 by omega, regs1 0 (by decide) (by decide), L.rax, writerNr],
    by rw [show k + (t1 + 1) = k + t1 + 1 by omega, regs1 7 (by decide) (by decide), L.rdi, writerFd],
    by rw [show k + (t1 + 1) = k + t1 + 1 by omega, regs1 6 (by decide) (by decide), L.rsi, writerBuf],
    by rw [show k + (t1 + 1) = k + t1 + 1 by omega, regs1 2 (by decide) (by decide), L.rdx, writerCnt],
    askedWPos, askedWLen⟩

end Exchange
end JobChannel.HTTPS.Agent.Low
