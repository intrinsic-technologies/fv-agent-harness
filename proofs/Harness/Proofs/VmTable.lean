import Harness.Proofs.VmLookup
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

def fixedTable (s : Fin 16) (x : Word) :=
  TableBytes c6iMetalLayout x ∧ ¬ area (Transfer.ptBase s) (32768*8) x.toNat

def kernelPaths (s : Fin 16) (mem : Ram) :=
  ∀ b, IsRoot b → LowTables (fixedTable s) b ceiling mem

def leafWrite (s : Fin 16) (a : Word) (len : Nat) :=
  ∀ i < len, area (Transfer.ptBase s) (32768*8) (a + num i).toNat

section Models
variable [b : Bindings] {s t : Cpu} {bs : List UInt8}

private theorem afterLeaf (h : Active root s)
    (tables : LowTables (fixedTable slot) root ceiling s.external.ram)
    (v : BitVec n) (safe : leafWrite slot a (n/8))
    (f : fixedPart t = fixedPart s) (eq : t.external = memStore s.external a v) :
    Active root t ∧ LowTables (fixedTable slot) root ceiling t.external.ram := by
  have tab : LowTables (fixedTable slot) root ceiling t.external.ram := by
    apply tables.of_agree
    intro x hx
    rw [eq,store_ram]
    exact memStore_getElem?_of_ne _ _ _ _ fun i hi he => hx.2 (he ▸ safe i hi)
  exact ⟨h.of_fixedPart f (tab.mono (fun _ hx => hx.1) (Nat.le_refl _)),tab⟩

@[instance_reducible] def leafFetch (root : Word) (slot : Fin 16) : MemoryModel Uart.Bus where
  toMemoryLayout := layout
  ModelReady s := Active root s ∧ LowTables (fixedTable slot) root ceiling s.external.ram
  FetchReady s := Active root s
  modelReady_of_fixedPart h f mem := ⟨h.1.change f mem,by rw [mem]; exact h.2⟩
  modelReady_fetchReady h := h.1.change rfl rfl
  fetchReady_afterFetches h _ := h.change rfl rfl
  fetchReady_cs h := h.cpu.cs
  fetchReady_lma h := h.cpu.efer.lma
  fetchReady_cr0 h := h.cr0.toProtectedModePaging
  fetchSegment _ := ⟨_,rfl⟩
  fetchByte s k ip byte h _ hm seg hs := by
    have eq : seg = nullDataSegment s.CS := (Except.ok.inj hs).symm
    subst seg
    have h : Active root s := h
    obtain ⟨byteAt,lo,hi⟩ : s.external.ram[ip]? = some byte ∧ Regular ip := hm
    exact h.fetchByte k ip byte lo hi ((low_read _ hi).trans byteAt)

@[instance_reducible] def leafData (root : Word) (slot : Fin 16) :
    @DataModel Uart.Bus _ _ _ _ (leafFetch root slot) :=
  letI := leafFetch root slot
  { DataReady := Active root
    Accessible := fun _ m a n => Backed m.ram a n
    dataReady_cs := fun h => h.cpu.cs
    dataReady_lma := fun h => h.cpu.efer.lma
    dataReady_debug := fun h => h.cpu.debug
    dataReady_cpl := fun h => by rw [h.kernel]; decide
    dataReady_smrr := fun h => h.smrr
    dataReady_oracle := fun h _ => h.change rfl rfl
    modelReady_dataReady := fun h => h.1
    dataReady_of_fixedPart := fun h f eq => h.change f eq
    modelReady_segments := fun h useStack => by
      have h : Active root _ := h.1
      cases useStack
      · exact ⟨h.dsCode,h.dsData⟩
      · exact ⟨h.ssCode,h.ssData⟩
    StoreSafe := leafWrite slot
    modelReady_memStore := fun _ _ v h _ safe f eq => afterLeaf h.1 h.2 v safe f eq
    alignmentOff := fun h => alignment _ h.cr0
    canonical := fun h lin count pos low ignoreLAM => by
      have low : lin.toNat + count ≤ 2^32 := low
      exact h.canonical lin count (by omega) low ignoreLAM
    lass := fun h => h.checkLASS
    accessible_present := fun h i hi => by rw [present]; exact h.live i hi
    accessible_write := fun a b h =>
      ⟨h.lo,h.hi,fun i hi => grows _ a _ b (h.live i hi)⟩
    read_write_self := fun m _ _ b h _ i lt => by
      rw [low_read _ (h.low lt),byte_ram,Std.ExtHashMap.getElem?_insert]
      simp
    read_write_offset := fun m _ _ b h =>
      read_other m b fun eq => h (congrArg (fun x : BitVec 64 => x.toNat % 4096) eq)
    translate := fun h linear access count num pos _ shadow _ cpl _ mem =>
      h.translateAccess linear access count num pos shadow (cpl.trans h.kernel) mem.lo mem.hi }

theorem leafStore {op : Cpu → X86Proofs.Effect} {pre : Cpu → Prop}
    {C : Prop} (h : At root s p C) (q : Word) (v : Word) (wr : Backed s.external.ram a 8)
    (tables : LowTables (fixedTable slot) root ceiling s.external.ram)
    (run : @StepEffect Uart.Bus _ _ _ _ (leafFetch root slot) pre (codeRange p bs) op)
    (same : @StepExact Uart.Bus _ _ _ _ (leafFetch root slot) pre (codeRange p bs) op)
    (ok : pre s) (part : Slice p bs)
    (mem : (applyWrites s (op s).writes).external = memStore s.external a v)
    (dest : (op s).rip = q)
    (regs : ∀ j, Component.reg j ∉ (op s).components) :
    ∃ t, Store root s t q a v := by
  letI : MemoryLayout Uart.Bus := layout
  letI := leafFetch root slot
  letI := leafData root slot
  have ready : ReadyToStep s := ⟨h.ready.cpu,h.ready.running,h.ready.decoder,h.ready,tables⟩
  have here := part.fetch (s := s) h.code
  obtain ⟨t,step,ok',e⟩ := run s ready here ok
  have eq := (same s ready here ok t step).trans mem
  refine ⟨t,⟨⟨step,ok'.model.1,e.rip.trans dest,eq,?_,?_,e.agrees.rest⟩,?_⟩⟩
  · rw [eq,store_ram]
  · rw [eq,store_quiet _ _ _ (fun _ lt => wr.low lt)]
  · exact fun j => e.agrees.agree (.reg j) (regs j) rfl

end Models

theorem leafAddress (s : Fin 16) {j : Nat} (lt : j < 32768)
    (a : Word) (eq : a = Transfer.ptBase s + num (j*8)) :
    leafWrite s a 8 ∧ ∀ i < 8, remoteByte (a + num i) := by
  have b : 0x1a00000 ≤ (Transfer.ptBase s).toNat ∧
      (Transfer.ptBase s).toNat + 32768*8 ≤ 0x21a00000 := by clear eq; revert s; decide +kernel
  have ea : a.toNat = (Transfer.ptBase s).toNat + j*8 := by
    rw [eq,BitVec.toNat_add,Transfer.wordNat (by omega),Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro i hi
    unfold area
    rw [BitVec.toNat_add,Transfer.wordNat (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · intro i hi
    left
    rw [BitVec.toNat_add,Transfer.wordNat (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem deviceQuiet {t : Cpu} (kernel : Kernel) (h : EffectAt r k root t p a w)
    (far : ∀ i < 8, remoteByte (a + num i)) : NoIssue r k := by
  constructor
  intro σ m action sync env empty count
  apply Device.quiet sync env _ empty (count.trans (h.cpu kernel).2.symm)
  obtain ⟨b,link,cfg⟩ := actual kernel r k
  have same : m.bus.cfg = Boot.card r.world.deviceMac :=
    (congrArg NicState.cfg (sync.device.nic.symm.trans link.nic)).trans cfg
  intro mem found x hit
  rw [(h.cpu kernel).1] at found
  cases found
  rw [same] at hit
  refine (memStore_getElem?_of_ne _ _ _ _ ?_).symm
  intro i hi eq
  rw [←eq] at hit
  exact (far i hi).excluded hit

theorem commitLeaf {t : Cpu} (o : Ordinary r) (bank : Bank r k) (covered : r.Covered k)
    (paths : kernelPaths slot (M r k)) (rd : Backed (M r k) a 8)
    (safe : leafWrite slot a 8) (far : ∀ i < 8, remoteByte (a + num i))
    (st : @Store (binding r k) root (stage r k) t q a 64 w) :
    Write r k root q a w ∧ kernelPaths slot (M r (k+1)) ∧ Backed (M r (k+1)) a 8 := by
  letI := binding r k
  have eff : EffectAt r k root t q a w := st.toWriteEdge
  have res : quietResult r k t := eff.processor o.booted
  have next (x : Word) (hx : region x) : (M r (k+1))[x]? = (memStore (M r k) a w)[x]? := by
    rcases hx with lo|hi
    · exact eff.after o.booted covered lo
    unfold M
    rw [Device.outside o.booted covered (congrArg Prod.fst (eff.processor o.booted)) hi.excluded]
    change t.external.ram[x]? = _
    rw [st.ram,stage_ram]
  have tab : kernelPaths slot (M r (k+1)) := by
    intro b hb
    apply (paths b hb).of_agree
    intro x hx
    rw [next x (.inr (.inl hx.1))]
    refine memStore_getElem?_of_ne _ _ _ _ ?_
    intro i lt eq
    rw [←eq] at hx
    exact hx.2 (safe i lt)
  have bank' : Bank r (k+1) := by
    refine ⟨?_,fun b hb => (tab b hb).mono (fun _ hx => hx.1) (Nat.le_refl _)⟩
    intro x hx
    rw [next x (.inl (by unfold schedulerByte at hx; omega))]
    exact memStore_isSome _ _ _ _ (bank.live x hx)
  have fixed : fixedPart (stage r (k+1)) = fixedPart (stage r k) := by
    rw [res.next o]; exact st.fixed
  have tr : Trail r k (k+1) (area a 8) := by
    apply one (deviceQuiet o.booted eff far) _ (.ofFixed fixed)
    intro x hx miss
    rw [next x hx]
    refine memStore_getElem?_of_ne _ _ _ _ ?_
    intro i lt eq
    have hi : i < 8 := lt
    have loc := rd.addr hi
    rw [eq] at loc
    exact miss (by unfold area; omega)
  refine ⟨⟨⟨⟨res.atNext o st.ready st.pc covered,bank'⟩,tr⟩,fixed,?_,?_⟩,tab,rd.lo,rd.hi,?_⟩
  · refine Eq.trans (loadEq _ _ ?_) (memLoad_memStore (M r k) a (by decide) (by decide) w)
    intro i hi
    exact next _ (.inr (far i hi))
  · intro j
    unfold R
    rw [res.next o]
    exact st.regs j
  · intro i hi
    change ((M r (k+1))[a + num i]?).isSome = true
    rw [next _ (.inr (far i hi))]
    exact memStore_isSome _ _ _ _ (rd.live i hi)

theorem installEntry (o : Ordinary r) (h : Here r k root 0x205489)
    (base : IsRoot root) (paths : kernelPaths slot (M r k))
    (lt : i < 16384) (loc : a = Transfer.ptBase slot + num (i*8))
    (addr : R r k 3 + (R r k 14 <<< 3) + 0 = a) (rd : Backed (M r k) a 8) :
    Write r k root 0x20548d a (R r k 12) ∧ kernelPaths slot (M r (k+1)) ∧ Backed (M r (k+1)) a 8 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := leafFetch root slot
  letI := leafData root slot
  let am : AddrMode := .sib 3 (some 14) 3 .none
  have eq : am.addr (stage r k) 0x20548d = a := addr
  obtain ⟨safe,far⟩ := leafAddress slot (Nat.lt_trans lt (by decide)) a loc
  have table : LowTables (fixedTable slot) root ceiling (stage r k).external.ram := by
    rw [stage_ram]; exact paths root base
  have valid : DataWritable (stage r k) (am.addr (stage r k) 0x20548d) 8 := by
    rw [eq]; exact ⟨rd.limit,rd.busData,safe⟩
  have out : ∃ t, Store root (stage r k) t 0x20548d a (R r k 12) := by
    have wr := rd.busData
    rw [←eq] at wr ⊢
    exact leafStore h.dest 0x20548d (R r k 12) wr table
      (mov_m64_r64_effect_step_data 0x205489 0x4e (by decide) 4 am (by decide) rfl rfl)
      (mov_m64_r64_effect_exact_data 0x205489 0x4e (by decide) 4 am (by decide) rfl rfl)
      ⟨h.dest.pc,valid⟩ (by unfold am; exact bytes205489) (by exact Lift.applyWrites_mem_external _ _ _)
      rfl (by intro j; simp)
  obtain ⟨t,st⟩ := out
  exact commitLeaf o h.bank h.dest.covered paths rd safe far st

theorem clearEntry (o : Ordinary r) (h : Here r k root 0x2055de)
    (base : IsRoot root) (paths : kernelPaths slot (M r k))
    (lt : i < 16384) (loc : a = Transfer.ptBase slot + num (i*8))
    (addr : R r k 10 + (R r k 9 <<< 3) + 0 = a) (rd : Backed (M r k) a 8) :
    Write r k root 0x2055e6 a (0 : Word) ∧ kernelPaths slot (M r (k+1)) ∧ Backed (M r (k+1)) a 8 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := leafFetch root slot
  letI := leafData root slot
  let am : AddrMode := .sib 10 (some 9) 3 .none
  have eq : am.addr (stage r k) 0x2055e6 = a := addr
  obtain ⟨safe,far⟩ := leafAddress slot (Nat.lt_trans lt (by decide)) a loc
  have table : LowTables (fixedTable slot) root ceiling (stage r k).external.ram := by
    rw [stage_ram]; exact paths root base
  have valid : DataWritable (stage r k) (am.addr (stage r k) 0x2055e6) 8 := by
    rw [eq]; exact ⟨rd.limit,rd.busData,safe⟩
  have out : ∃ t, Store root (stage r k) t 0x2055e6 a (0 : Word) := by
    have wr := rd.busData
    rw [←eq] at wr ⊢
    exact leafStore h.dest 0x2055e6 (0 : Word) wr table
      (mov_m64_imm32_effect_step_data 0x2055de 0x4b (by decide) am (by decide) rfl rfl 0)
      (mov_m64_imm32_effect_exact_data 0x2055de 0x4b (by decide) am (by decide) rfl rfl 0)
      ⟨h.dest.pc,valid⟩ (by unfold am; exact bytes2055de) (by exact Lift.applyWrites_mem_external _ _ _)
      rfl (by intro j; simp [movM64Imm32Effect])
  obtain ⟨t,st⟩ := out
  exact commitLeaf o h.bank h.dest.covered paths rd safe far st

end VmClock
end JobChannel.HTTPS.Agent.Low
