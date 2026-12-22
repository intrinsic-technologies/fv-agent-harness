import Harness.Proofs.DeviceRegisterStep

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

namespace Direct

abbrev directOffset : Address := 0xffff800000000000

structure HighPath (T : BitVec 64 → Prop) (ram : Ram) (cr3 pa : BitVec 64) (p : Harness.Proofs.KernelSupport.Paging.Path) : Prop where
  entries : p.InRam ram cr3 (pa + directOffset)
  valid : p.Ready
  resolves : physical p.pte (pa + directOffset) = pa
  writable : ∀ l, (p.translation l).is_write_allowed = true
  supervisor : ∀ l, (p.translation l).is_user_mode_address = false
  pat : ∀ l, (p.translation l).page_pat_pcd_pwt = 0
  frozen : ∀ addr ∈ TableSlots p cr3 (pa + directOffset), ∀ i < 8, T (addr + BitVec.ofNat 64 i)

def HighTables (T : BitVec 64 → Prop) (cr3 : BitVec 64) (ram : Ram) : Prop :=
  ∀ pa : BitVec 64, 2 ^ 32 ≤ pa.toNat → pa.toNat < 2 ^ 38 → ∃ p, HighPath T ram cr3 pa p

theorem HighPath.of_agree {T : BitVec 64 → Prop} {ram ram' : Ram} {cr3 pa : BitVec 64} {p : Harness.Proofs.KernelSupport.Paging.Path}
    (h : HighPath T ram cr3 pa p) (agree : ∀ x, T x → ram'[x]? = ram[x]?) :
    HighPath T ram' cr3 pa p := by
  have keep {addr val} (hm : addr ∈ TableSlots p cr3 (pa + directOffset)) (e : EntryAt ram addr val) :
      EntryAt ram' addr val :=
    EntryAt.of_agree e fun i hi => agree _ (h.frozen addr hm i hi)
  exact { h with entries := ⟨keep (by simp [TableSlots]) h.entries.l4,
    keep (by simp [TableSlots]) h.entries.l3, keep (by simp [TableSlots]) h.entries.l2,
    keep (by simp [TableSlots]) h.entries.l1⟩ }

theorem HighTables.of_agree {T : BitVec 64 → Prop} {ram ram' : Ram} {cr3 : BitVec 64}
    (h : HighTables T cr3 ram) (agree : ∀ x, T x → ram'[x]? = ram[x]?) :
    HighTables T cr3 ram' := fun pa hlo hhi =>
  let ⟨p, hp⟩ := h pa hlo hhi
  ⟨p, hp.of_agree agree⟩

structure Enabled [b : Bindings] (root : Word) (s : Cpu) : Prop where
  width : 38 ≤ b.processor.config.Max_Physical_Address
  typed : ∀ pa : Word, pa.toNat < 2 ^ 38 →
    @Bindings.MemoryType.lookup _ b.processor b.memoryType b.cacheControl s pa 0 =
      .ok .Memory_Type_Write_Back
  high : HighTables (TableBytes c6iMetalLayout) root s.external.ram

abbrev Mapped (r : KernelRun) (k : Nat) (root : Word) :=
  @Enabled (binding r k) root (stage r k)

section
variable [b : Bindings]

theorem Enabled.keep (h : Enabled root s) (f : fixedPart t = fixedPart s)
    (same : ∀ x, TableBytes c6iMetalLayout x → t.external.ram[x]? = s.external.ram[x]?) :
    Enabled root t :=
  ⟨h.width,fun pa hp => ((getMemoryType_readOnly pa 0 s).2 t (.of_fixedPart f)).trans
    (h.typed pa hp),h.high.of_agree same⟩

end

theorem Mapped.keep {l : Nat} (h : Mapped r k root) (pres : Held r k l) :
    Mapped r l root := by
  letI := binding r k
  have update : Enabled root (stage r l) := Enabled.keep h pres.fixed (by
    intro x hx
    rw [stage_ram,stage_ram]
    exact pres.ram _ (.inl hx))
  exact @Enabled.mk (binding r l) root _ update.width update.typed update.high

theorem leafReserved {pte va pa : Address} (map : physical pte va = pa)
    (hi : pa.toNat < 2 ^ 38) {n : Nat} (ge : 38 ≤ n) (le : n ≤ 52) :
    pte.extractLsb' n (52 - n) = 0 := by
  have e := congrArg BitVec.toNat map
  rw [physical_toNat] at e
  have h : pte.extractLsb' 38 14 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    change pte.toNat / 2 ^ 38 % 2 ^ 14 = 0
    omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have x := congrArg (·.getLsbD (n - 38 + i)) h
  simp only [BitVec.getLsbD_extractLsb'] at x ⊢
  simp only [show n - 38 + i < 14 by omega, decide_true, Bool.true_and,
    show 38 + (n - 38 + i) = n + i by omega] at x
  simp [hi, x]

variable [b : Bindings]

theorem translate (r : Active root s) (h : Enabled root s)
    (l : Address_Translation) (access : Memory_Access_Type)
    (shadow : l.is_shadow_stack_access = false) (cpl : l.translation_cpl = 0)
    {pa : Address} (lo : 2 ^ 32 ≤ pa.toNat) (hi : pa.toNat < 2 ^ 38)
    (addr : l.linear_address = pa + directOffset) :
    ∃ tr, (Translate l access).run s = (.ok tr, s) ∧ tr.physical_address = pa ∧
      tr.size_in_bytes = l.num_bytes ∧ tr.memory_type = .Memory_Type_Write_Back := by
  obtain ⟨p, hp⟩ := h.high pa lo hi
  obtain ⟨n, hn, ge, le⟩ := wideWidth r.maxPA
  have bound := h.width
  have step (a : Address) (hm : a ∈ TableSlots p root (pa + directOffset)) :
      a.toNat < 2 ^ 32 := by
    have hmem := hp.frozen a hm 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hmem
    have : a.toNat < 0x21a00000 := hmem.2
    omega
  have c4 := highClear_of_slot (step (slot p.pml4e (pa + directOffset) 30) (by simp [TableSlots]))
  have c3 := highClear_of_slot (step (slot p.pdpte (pa + directOffset) 21) (by simp [TableSlots]))
  have c2 := highClear_of_slot (step (slot p.pde (pa + directOffset) 12) (by simp [TableSlots]))
  have mapped : physical p.pte l.linear_address = pa := addr.symm ▸ hp.resolves
  have typed : (Get_Memory_Type (physical p.pte l.linear_address)
      (p.translation l).page_pat_pcd_pwt).run s = (.ok .Memory_Type_Write_Back, s) := by
    rw [hp.pat, mapped]
    exact (getMemoryType_readOnly pa 0).run_of_result (h.typed _ hi)
  have sup : (l.translation_cpl == 3 && !l.is_implicit_supervisor_mode_access) = false := by
    rw [cpl]; rfl
  exact ⟨_, bus_wideTranslateSupervisor s l access p
    (by rw [r.cr3eq,addr]; exact (hp.of_agree (table s.external)).entries)
    hp.valid r.smrr r.cr4 r.pks n hn ge le (wideBits_of_high c4 ge le)
    (wideBits_of_high c3 ge le) (wideBits_of_high c2 ge le) (leafReserved mapped hi (by omega) le)
    r.decoder.cetSS shadow r.cpu.efer.lme sup (hp.supervisor l) (fun _ => hp.writable l) _ typed,
    mapped, rfl, rfl⟩

end Direct
end JobChannel.HTTPS.Agent.Low
