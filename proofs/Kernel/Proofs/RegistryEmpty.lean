import Kernel.Proofs.RegistryRefs
import Kernel.Proofs.PagingInit
import Kernel.Proofs.RegistryRoles

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry

open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Direct SymbolRegions FieldRegions
set_option autoImplicit false

local notation "lm" => KernelLinkMap.pinned

def fileBytes (p : Addr) : Prop :=
  (∃ i : Fin 16, Window (0x20d210 + 912 * i.val + 776) 128 p) ∨
  (0x211d60 ≤ p.toNat ∧ p.toNat < 0x222ae0)

def EmptyFiles (m : Ram) : Prop := ∀ p, fileBytes p → peek m p = some 0

variable {m n : Ram} {a : Addr} {w : InitialWorld} {e : PlatformEnv}
  {sig : SignalSchedule} {b : PlatformState} {k : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem file_bounds {p : Addr} (hp : fileBytes p) : 0x20d210 ≤ p.toNat ∧ p.toNat < 0x222ae0 := by
  rcases hp with ⟨i,h⟩ | h
  · unfold Window at h
    omega
  · omega

theorem files_at_paging (hb : Booted pin w e b) (h : Paging.Exit w e sig b k) :
    EmptyFiles (traceWith e sig b k).cpu.external := by
  intro p hp
  have bounds := file_bounds hp
  have bss : inBSS p := by unfold inBSS; omega
  exact (h.2.2.2.data p ⟨.inr bss, by unfold Window; omega⟩).trans (boot_bss hb p bss)

omit [Kernel.Proofs.NetworkConfig] in
theorem fd_present (pres : Present m) :
    ∀ r ∈ fdInvSupport, ∀ j < r.size, (m[BitVec.ofNat 64 (r.start + j)]?).isSome := by
  have bounds : ∀ r ∈ fdInvSupport,
      0x20d210 ≤ r.start ∧ r.start + r.size ≤ 0x222ae0 := by decide +kernel
  intro r hr j hj
  have := bounds r hr
  refine pres _ (.inl (.inl ?_))
  rw [addr_nat (by omega)]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem file_frame (h : AgreeOn fdInvFieldSupport m n) : Frame fileBytes m n := by
  intro p hp
  rcases hp with ⟨i,hp⟩ | ⟨lo,hi⟩
  · have hi : procFdsRegion i ∈ procFdsSupport :=
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    exact frame_of_agree h (List.mem_append_left _ hi) p hp
  · by_cases small : p.toNat < 0x212960
    · have mem : ofilesRegion ∈ fdRegions := List.mem_cons_self
      exact frame_of_agree h (List.mem_append_right _ mem) p ⟨lo,small⟩
    · have mem : pipesRegion ∈ fdRegions := by decide
      exact frame_of_agree h (List.mem_append_right _ mem) p ⟨Nat.le_of_not_lt small,hi⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem EmptyFiles.frame (h : EmptyFiles m) (f : Frame fileBytes m n) : EmptyFiles n :=
  fun p hp => (f p hp).trans (h p hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem EmptyFiles.of_frame (h : EmptyFiles m) {P : Addr → Prop} (f : Frame P m n)
    (sub : ∀ p, fileBytes p → P p) : EmptyFiles n :=
  h.frame (f.mono sub)

omit [Kernel.Proofs.NetworkConfig] in
theorem EmptyFiles.of_clear (h : EmptyFiles m) {start len : Nat}
    (zero : Direct.Bytes n start len (fun _ => 0))
    (f : Frame (fun p => fileBytes p ∧ ¬ Window start len p) m n) : EmptyFiles n := by
  intro p hp
  by_cases hit : Window start len p
  · unfold Window at hit
    have eq := zero (p.toNat - start) (by omega)
    rw [Nat.add_sub_of_le hit.1, BitVec.ofNat_toNat, BitVec.setWidth_eq] at eq
    exact eq
  · exact (f p ⟨hp,hit⟩).trans (h p hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem fd_inside (i : Fin 16) (d : Fin 32) : Inside fileBytes (Transport.fdAddr lm i d) 4 := by
  rw [fd_address]
  change Inside fileBytes (BitVec.ofNat 64 (0x20d210 + 912 * i.val + (776 + 4 * d.val))) 4
  unfold Inside
  rw [addr_nat (by omega)]
  refine ⟨by omega, by omega, fun p lo hi => .inl ⟨i, ?_⟩⟩
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ofile_inside (j : Fin 128) :
    Inside fileBytes (Transport.openFileAddr lm j.val) 24 := by
  rw [ofile_address]
  change Inside fileBytes (BitVec.ofNat 64 (0x211d60 + 24 * j.val)) 24
  unfold Inside
  rw [addr_nat (by omega)]
  exact ⟨by omega, by omega, fun p lo hi => .inr ⟨by omega, by omega⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem pipe_inside (i : Fin 16) :
    Inside fileBytes (Transport.pipeAddr lm i.val) 4120 := by
  rw [pipe_address]
  change Inside fileBytes (BitVec.ofNat 64 (0x212960 + 4120 * i.val)) 4120
  unfold Inside
  rw [addr_nat (by omega)]
  exact ⟨by omega, by omega, fun p lo hi => .inr ⟨by omega, by omega⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem EmptyFiles.value (h : EmptyFiles m) {width : Nat}
    (ha : Inside fileBytes a (width / 8)) : BusMemory.ValueAt m a (0 : BitVec width) := by
  intro u hu
  rw [h _ (ha.byte u hu)]
  simp [storedByte]

omit [Kernel.Proofs.NetworkConfig] in
theorem EmptyFiles.fd_value (h : EmptyFiles m) (i : Fin 16) (d : Fin 32) :
    BusMemory.ValueAt m (Transport.fdAddr lm i d) 0#32 :=
  h.value (fd_inside i d)

omit [Kernel.Proofs.NetworkConfig] in
theorem EmptyFiles.handle (h : EmptyFiles m) (i : Fin 16) (d : Fin 32) :
    memLoad m (Transport.fdAddr lm i d) 16 = 0 := by
  have area := (fd_inside i d).sub 0 2 (by decide)
  rw [show Transport.fdAddr lm i d + BitVec.ofNat 64 0 =
    Transport.fdAddr lm i d from BitVec.add_zero _] at area
  exact (h.value (width := 16) area).ram rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem EmptyFiles.refs_value (h : EmptyFiles m) (j : Fin 128) :
    BusMemory.ValueAt m (Transport.openFileAddr lm j.val) 0#32 := by
  have area := (ofile_inside j).sub 0 4 (by decide)
  rw [show Transport.openFileAddr lm j.val + BitVec.ofNat 64 0 =
    Transport.openFileAddr lm j.val from BitVec.add_zero _] at area
  exact h.value area

omit [Kernel.Proofs.NetworkConfig] in
theorem EmptyFiles.kind (h : EmptyFiles m) (j : Fin 128) :
    memLoad m (Transport.openFileAddr lm j.val + 4) 32 = 0 := by
  have area : Inside fileBytes (Transport.openFileAddr lm j.val + 4) 4 :=
    (ofile_inside j).sub 4 4 (by decide)
  exact (h.value (width := 32) area).ram rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem EmptyFiles.pipe_value (h : EmptyFiles m) (i : Fin 16) :
    BusMemory.ValueAt m (Transport.pipeAddr lm i.val) 0#32 := by
  have area := (pipe_inside i).sub 0 4 (by decide)
  rw [show Transport.pipeAddr lm i.val + BitVec.ofNat 64 0 =
    Transport.pipeAddr lm i.val from BitVec.add_zero _] at area
  exact h.value area

end Kernel.Proofs.Registry
