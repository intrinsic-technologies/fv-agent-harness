import Kernel.Spec.Machine.Virtual
import Harness.Proofs.KernelSupport.Paging
import Harness.Proofs.KernelSupport.TrapsPio
import Harness.Proofs.KernelSupport.LiftedRing0.Execution
import X86Proofs.Lift.BareMachine
import X86Proofs.Lift.Low8
import X86Proofs.VM.Instrs
import X86Proofs.Lift.InstrShapes
import Harness.Proofs.KernelSupport.LiftedEth.eth_filter_check

namespace Harness.Proofs.KernelSupport.LifterPaging

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift
open Harness.Proofs.KernelSupport.Paging

abbrev Address := BitVec 64

def Canonical48 (va : Address) : Prop :=
  va.toNat < 2^47 ∨ 2^64 - 2^47 ≤ va.toNat

theorem canonical48_run {va : Address} (h : Canonical48 va) :
    Is_Canonical_Wrt_Position va 48 = .ok true := by
  change (if va.extractLsb' 47 1 == (0 : BitVec 1)
    then Except.ok (va.extractLsb' 48 16 == (0 : BitVec 16))
    else Except.ok (va.extractLsb' 48 16 == BitVec.allOnes 16)) = _
  have bound := va.isLt
  rcases h with h | h
  · have bit : va.extractLsb' 47 1 = 0 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      change va.toNat / 2^47 % 2^1 = 0
      omega
    have top : va.extractLsb' 48 16 = 0 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      change va.toNat / 2^48 % 2^16 = 0
      omega
    rw [bit, top]
    rfl
  · have bit : va.extractLsb' 47 1 = 1 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      change va.toNat / 2^47 % 2^1 = 1
      omega
    have top : va.extractLsb' 48 16 = BitVec.allOnes 16 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_allOnes,
        Nat.shiftRight_eq_div_pow]
      omega
    rw [bit, top]
    rfl

abbrev AddressSpace := Kernel.Spec.Machine.AddressSpace

def TableSlots (p : Path) (cr3 va : Address) : List Address :=
  [slot cr3 va 39, slot p.pml4e va 30, slot p.pdpte va 21, slot p.pde va 12]

structure Mapping (a : AddressSpace) (ram : Ram) (va pa : Address) (p : Path) : Prop where
  canonical : Canonical48 va
  bounded : pa.toNat < 2^48
  entries : p.InRam ram a.cr3 va
  valid : p.Ready
  resolves : physical p.pte va = pa
  tables : ∀ addr ∈ TableSlots p a.cr3 va, ∀ i < 8,
    a.tableFrame ((addr + BitVec.ofNat 64 i).toNat / 4096)

def Backed (a : AddressSpace) (ram : Ram) : Prop :=
  ∀ va pa, a.vaToPa va = some pa → ∃ p, Mapping a ram va pa p

structure PagedReady [b : Bindings] (a : AddressSpace) (s : RamState) : Prop where
  cpu : CpuReady s
  running : Prelude.ExecutionReady s
  decoder : DecoderFeatures s
  kernel : s.CPL = 0
  root : s.CR3 = a.cr3
  cr0 : Prelude.SupportedIntegerCR0 s.CR0
  cr4 : Prelude.SupportedIntegerCR4 s.CR4
  pks : s.CR4.PKS = 0
  lme : s.IA32_EFER.LME = 1
  maxPA : b.processor.config.Max_Physical_Address = 52
  smrr : Prelude.SMRRUnblocked b s
  backed : Backed a s.external

def TablesAgree (a : AddressSpace) (before after : Ram) : Prop :=
  ∀ pa : Address, a.tableFrame (pa.toNat / 4096) → after[pa]? = before[pa]?

theorem Mapping.of_tablesAgree {a ram ram' va pa p} (m : Mapping a ram va pa p)
    (agree : TablesAgree a ram ram') : Mapping a ram' va pa p := by
  have keep {addr val} (h : addr ∈ TableSlots p a.cr3 va) (e : EntryAt ram addr val) :
      EntryAt ram' addr val := by
    obtain ⟨bytes, read, bits⟩ := e
    exact ⟨bytes, fun i hi => (agree _ (m.tables addr h i hi)).trans (read i hi), bits⟩
  exact { m with entries := ⟨keep (by simp [TableSlots]) m.entries.l4,
    keep (by simp [TableSlots]) m.entries.l3, keep (by simp [TableSlots]) m.entries.l2,
    keep (by simp [TableSlots]) m.entries.l1⟩ }

theorem Mapping.write {a ram va pa p dst} {b : UInt8} (m : Mapping a ram va pa p)
    (apart : ¬ a.tableFrame (dst.toNat / 4096)) : Mapping a (ram.insert dst b) va pa p := by
  apply m.of_tablesAgree
  intro addr ht
  have ne : dst ≠ addr := fun eq => apart (eq ▸ ht)
  simp [Std.ExtHashMap.getElem?_insert, ne]

theorem PagedReady.of_fixedPart [Bindings] {a s t} (r : PagedReady a s)
    (f : fixedPart t = fixedPart s) (backed : Backed a t.external) : PagedReady a t := by
  have c := SameControls.of_fixedPart f
  have cs : t.CS = s.CS := congrArg (·.CS) f
  have ef : t.IA32_EFER = s.IA32_EFER := congrArg (·.IA32_EFER) f
  have dr : t.DR7 = s.DR7 := congrArg (·.DR7) f
  have ae : t.AET_EVENT_CTRL = s.AET_EVENT_CTRL := congrArg (·.AET_EVENT_CTRL) f
  exact ⟨⟨cs ▸ r.cpu.cs, ef ▸ r.cpu.efer, c.cr4 ▸ r.cpu.cr4, dr ▸ r.cpu.debug,
    ae ▸ r.cpu.aet⟩, executionReady_of_fixedPart r.running f, r.decoder.of_sameControls c,
    (congrArg (·.CPL) f).trans r.kernel, (congrArg (·.CR3) f).trans r.root,
    c.cr0 ▸ r.cr0, c.cr4 ▸ r.cr4, c.cr4 ▸ r.pks, ef ▸ r.lme, r.maxPA,
    smrrUnblocked_of_sameControls c r.smrr, backed⟩

theorem PagedReady.write [Bindings] {a s dst} (r : PagedReady a s) (b : UInt8)
    (apart : ¬ a.tableFrame (dst.toNat / 4096)) :
    PagedReady a {s with external := s.external.insert dst b} := by
  apply r.of_fixedPart (by rfl)
  intro va pa mapped
  obtain ⟨p, m⟩ := r.backed va pa mapped
  exact ⟨p, m.write apart⟩

abbrev View := Kernel.Spec.Machine.View

instance {a : AddressSpace} : MemoryLayout (View a) where
  limit := 2^64 - 2^32
  limit_le := by decide
  limit_room := by decide
  CodeByte m va b := PhysicalMemory.read m va = some b
  Cell := Address
  cellByte m pa := m.ram[pa]?
  Touches _ addrs pa := ∃ va, addrs va ∧ a.vaToPa va = some pa
  Grows m n := MemoryLayout.Grows m.ram n.ram
  grows_refl m := MemoryLayout.grows_refl m.ram
  grows_trans := MemoryLayout.grows_trans (σ := Ram)
  touches_of_grows _ _ _ h := h
  touches_mono h := fun ⟨va, hv, hm⟩ => ⟨va, h _ hv, hm⟩
  grows_write m va b := by
    cases hm : a.vaToPa va <;> simp only [PhysicalMemory.write, hm]
    · exact MemoryLayout.grows_refl _
    · exact MemoryLayout.grows_write _ _ _
  touches_empty := fun ⟨_, h, _⟩ => h.elim
  write_present m va vb b := by
    cases ha : a.vaToPa va <;> cases hb : a.vaToPa vb <;>
      simp [PhysicalMemory.read, PhysicalMemory.write, ha, hb, Std.ExtHashMap.getElem?_insert]
    split <;> simp
  cellByte_write m va b pa h := by
    cases hv : a.vaToPa va with
    | none => simp [PhysicalMemory.write, hv]
    | some dst =>
      have ne : dst ≠ pa := fun e => h ⟨va, rfl, e ▸ hv⟩
      simp [PhysicalMemory.write, hv, Std.ExtHashMap.getElem?_insert, ne]
  codeByte_of_cells := by
    intro m n va b _ cells old
    cases hv : a.vaToPa va with
    | none => simp [PhysicalMemory.read, hv] at old
    | some pa =>
      simpa [PhysicalMemory.read, hv] using
        (cells pa ⟨va, rfl, hv⟩).trans (by simpa [PhysicalMemory.read, hv] using old)

instance {a : AddressSpace} : WriteGuard (View a) where
  WritesOk code cs m := ∀ c ∈ cs, ∀ va, c.Covers va → ∃ pa, a.vaToPa va = some pa ∧
    (m.ram[pa]?).isSome ∧ ¬ a.tableFrame (pa.toNat / 4096) ∧
    ∀ x ∈ code, a.vaToPa x.1 ≠ some pa
  writesOk_of_noMem _ _ _ h := fun c hc x hx => (h c hc x hx).elim

abbrev hardware := @Kernel.Spec.Machine.hardware
abbrev lifted := Kernel.Spec.Machine.lifted

structure FetchConditions [Bindings] (a : AddressSpace) (s : RamState) : Prop where
  codeFlag : s.CS.is_code.isSome
  dataFlag : s.CS.is_64bit_mode_data_segment.isSome
  lam : Prelude.ReportsCPUFeature Bindings.processor s CPUID_LAM_Encoding false
  lass : Prelude.ReportsCPUFeature Bindings.processor s CPUID_LASS_Encoding false
  typed : ∀ va pa, a.vaToPa va = some pa → ∀ pat,
    ∃ mt, (Get_Memory_Type pa pat).run s = (.ok mt, s)

theorem FetchConditions.of_fixedPart [Bindings] {a s t} (h : FetchConditions a s)
    (f : fixedPart t = fixedPart s) : FetchConditions a t := by
  have cs : t.CS = s.CS := congrArg (·.CS) f
  have c := SameControls.of_fixedPart f
  refine ⟨cs ▸ h.codeFlag, cs ▸ h.dataFlag, reportsCPUFeature_of_sameControls c h.lam,
    reportsCPUFeature_of_sameControls c h.lass, ?_⟩
  intro va pa mapped pat
  obtain ⟨mt, hmt⟩ := h.typed va pa mapped pat
  exact ⟨mt, (getMemoryType_readOnly pa pat).run_of_related c (congrArg Prod.fst hmt)⟩

theorem mapped_read {a : AddressSpace} {va pa : Address} (m : View a)
    (h : a.vaToPa va = some pa) : PhysicalMemory.read m va = m.ram[pa]? := by
  simp [PhysicalMemory.read, h]

theorem mapped_write {a : AddressSpace} {va pa : Address} (m : View a)
    (h : a.vaToPa va = some pa) (b : UInt8) :
    (PhysicalMemory.write m va b).ram = m.ram.insert pa b := by
  simp [PhysicalMemory.write, h]

open X86.Machine.Bindings.PhysicalAccess

structure AccessSpan (a : AddressSpace) (ph : Address_Translation) (va : Address) (count : Nat) : Prop where
  cpl : ph.translation_cpl = 0
  split : ph.is_split_access = true →
    0 < ph.translation1.size_in_bytes ∧ ph.translation1.size_in_bytes < (count : Int)
  bytes : ∀ i < count, a.vaToPa (va + BitVec.ofNat 64 i) = some (physicalByteAddress ph i)

private theorem AccessSpan.check {a ph va} {n : Nat} (span : AccessSpan a ph va (n/8))
    (hn : n % 8 = 0) (s : RamState) :
    (checkTranslation (exception := Empty) ph n).run s = (.ok (), s) := by
  unfold checkTranslation
  rw [specM_bind_run _ _ (byteCount_run_nat n hn s)]
  cases hs : ph.is_split_access
  · rfl
  · obtain ⟨pos, lt⟩ := span.split hs
    have hfirst : ¬(ph.translation1.size_in_bytes ≤ 0 ∨
        ph.translation1.size_in_bytes ≥ ((n / 8 : Nat) : Int)) := by omega
    simp only [Bool.true_and, Int.ofNat_eq_natCast]
    split
    · rename_i h
      exact absurd ((Bool.or_eq_true _ _).mp h |>.imp of_decide_eq_true of_decide_eq_true) hfirst
    · rfl

theorem AccessSpan.write [b : Bindings] {a ph va} {n : Nat} (span : AccessSpan a ph va (n/8))
    (hn : n % 8 = 0) (s : RamState) (smrr : Prelude.SMRRUnblocked b s) (value : BitVec n)
    (present : ∀ i < n/8, (s.external[physicalByteAddress ph i]?).isSome) :
    (Physical_Mem_Write ph n value).run s =
      (.ok (), {s with
        external := (memStore (Kernel.Spec.Machine.View.mk (a := a) s.external) va value).ram
        traceEventsRev := ("isa.memory", "store") :: s.traceEventsRev}) := by
  have hc : Runtime.inRange ph.translation_cpl 0 3 = true := by rw [span.cpl]; rfl
  have writes := writeBytes_run (exception := Empty) n hn (physicalByteAddress ph) value s smrr present
  unfold Physical_Mem_Write
  simp only [x86_runtime, pure_bind, hc]
  apply specM_liftNoSourceException_run
  change (do
    checkTranslation ph n
    writeBytes n (physicalByteAddress ph) value
    Runtime.traceEvent "isa.memory" "store").run s = _
  rw [specM_bind_run _ _ (span.check hn s), specM_bind_run _ _ writes, traceEvent_run]
  let byte (i : Nat) := UInt8.ofNat (value.toNat >>> (8*i))
  have fold (l : List Nat) (ok : ∀ i ∈ l, i < n/8) (m : View a) :
      l.foldl (fun r i => r.insert (physicalByteAddress ph i) (byte i)) m.ram =
      (l.foldl (fun v i => PhysicalMemory.write v (va + BitVec.ofNat 64 i) (byte i)) m).ram := by
    induction l generalizing m with
    | nil => rfl
    | cons i is ih =>
      simp only [List.foldl_cons]
      rw [← mapped_write m (span.bytes i (ok _ List.mem_cons_self)) (byte i)]
      exact ih (fun j hj => ok j (List.mem_cons_of_mem i hj)) _
  exact congrArg (fun ram => (Except.ok (), {s with
    external := ram
    traceEventsRev := ("isa.memory", "store") :: s.traceEventsRev}))
    (fold _ (fun _ => List.mem_range.mp) ⟨s.external⟩)

@[instance_reducible] def fetchLayout (a : AddressSpace) : MemoryLayout Ram where
  limit := 2^64 - 2^32
  limit_le := by decide
  limit_room := by decide
  CodeByte m va b := ∃ pa, a.vaToPa va = some pa ∧ m[pa]? = some b
  Cell := Address
  cellByte m pa := m[pa]?
  write_present := MemoryLayout.write_present (σ := Ram)
  Grows := MemoryLayout.Grows (σ := Ram)
  grows_refl := MemoryLayout.grows_refl (σ := Ram)
  grows_trans := MemoryLayout.grows_trans (σ := Ram)
  grows_write := MemoryLayout.grows_write (σ := Ram)
  Touches _ P pa := P pa ∨ ∃ va, P va ∧ a.vaToPa va = some pa
  touches_of_grows _ _ _ h := h
  touches_mono h := Or.imp (fun hp => h _ hp) (fun ⟨va, hv, hm⟩ => ⟨va, h _ hv, hm⟩)
  touches_empty := fun h => h.elim id (fun ⟨_, hf, _⟩ => hf)
  cellByte_write m va b pa h := MemoryLayout.cellByte_write (σ := Ram) m va b pa (fun eq => h (.inl eq))
  codeByte_of_cells := by
    intro m n va b _ stable old
    obtain ⟨pa, mapped, hb⟩ := old
    exact ⟨pa, mapped, (stable pa (.inr ⟨va, rfl, mapped⟩)).trans hb⟩

namespace EthBlock

open Harness.Proofs.KernelSupport.LiftedEth.Fn.eth_filter_check (code live)
open X86Proofs.CFG X86Proofs.VM

abbrev movBytes : List UInt8 := [0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff]
abbrev nopBytes : List UInt8 := [0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0]

private abbrev afterMov : RegMap :=
  [(0,55),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(12,12),(13,13),
   (14,14),(15,15),(22,22),(23,23),(24,24),(25,25),(26,26),(27,27),(28,28),
   (29,29),(30,30),(39,39),(50,50),(51,51),(53,53),(54,54)]

private noncomputable def movOps {σ : Type} [PhysicalMemory σ] (p : Address) : Ops (OpOn σ) 55 57 :=
  .letOp (.out p (movR64Imm32Effect p 0 0xffffffff) [] (.reg (.gpr 0))) #v[]
    (.letOp (.exec p (fun s => s.RIP = p) (movR64Imm32Effect p 0 0xffffffff) []) #v[] .nil)

private noncomputable def nopTail {σ : Type} (p : Address) : Body σ 57 :=
  .letOp (.exec p (fun s => s.RIP = p) (fun _ => nopEffect p 11) []) #v[]
    (.terminate (.br ⟨.local 3, afterMov.args 58⟩))

noncomputable def instrs (σ : Type) [PhysicalMemory σ] (π : Placement) :
    InstrsOn σ Target Target.sig Reg.count :=
  .cons (entryMap (live 2)) (π.pc code 6) movBytes (movOps (π.pc code 6))
    (.last afterMov (π.pc code 7) nopBytes 1 (nopTail (π.pc code 7)))

end EthBlock

namespace Example

open Harness.Proofs.KernelSupport.PagingFixture (platform)
open Harness.Proofs.KernelSupport.LiftedEth.Fn
open X86Proofs.VM

local instance : Bindings := platform

def base : Address := 0xffff800000200000
def startVA := base + 0x1e

def blockBytes := (eth_filter_check.code.bytes.drop 0x1e).take 18

end Example

end Harness.Proofs.KernelSupport.LifterPaging
