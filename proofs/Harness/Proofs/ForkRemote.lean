import Harness.Proofs.ForkWord
import Harness.Proofs.ProbePages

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
open Device X86Proofs.VM Loop
namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)
variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}
open ForkBytes Dispatch
open Sched (M R)
variable {a b p q x y : Word} {i j n u : Nat} {src dst : Fin 16}

open X86Proofs.CFG X86Proofs.Lift
open _root_.JobChannel.HTTPS.Agent.Low.Direct (directOffset Enabled Mapped HighTables)

def ptBlock (s : Fin 16) := Transfer.ptBase s
def ptCell (s : Fin 16) (i : Nat) := ptBlock s + num (8*i)
def slotPage (s : Fin 16) (i : Nat) := c6iMetalLayout.slotBase s + num (4096*i)
def pageCell (a : Word) (i : Nat) := a + num (8*i)
def PteBytes (s : Fin 16) := RangeMask (ptBlock s) 262144
def FrozenPT (s : Fin 16) (x : Word) := TableBytes c6iMetalLayout x ∧ ¬ PteBytes s x

theorem addBound (hi : a.toNat + i < 2^64) : (a + num i).toNat = a.toNat + i :=
  BitVec.toNat_add_of_lt (by rw [Transfer.wordNat (by omega)]; exact hi) |>.trans
    (by rw [Transfer.wordNat (by omega)])

theorem ptNat (s : Fin 16) : (ptBlock s).toNat = 0x1c13000 + s.val*294912 := by
  revert s; decide

theorem ptCellNat (s : Fin 16) (lt : i < 16384) :
    (ptCell s i).toNat = (ptBlock s).toNat + 8*i :=
  addBound (by rw [ptNat]; omega)

theorem pageBounds (s : Fin 16) :
    2^32 ≤ (c6iMetalLayout.slotBase s).toNat ∧ (c6iMetalLayout.slotBase s).toNat + 67108864 ≤ 2^38 ∧
    (c6iMetalLayout.slotBase s).toNat % 4096 = 0 := by revert s; decide

theorem pageNat (s : Fin 16) (le : i ≤ 16384) :
    (slotPage s i).toNat = (c6iMetalLayout.slotBase s).toNat + 4096*i :=
  addBound (by have := pageBounds s; omega)

structure ForkMap (r : KernelRun) (k : Nat) (root : Word) (s : Fin 16) : Prop where
  map : Direct.Mapped r k root
  low : LowTables (FrozenPT s) root ceiling (M r k)
  high : HighTables (FrozenPT s) root (M r k)

theorem ForkMap.flow (map : ForkMap r k root slot) (fl : Flow r k l P)
    (sep : ∀ x, FrozenPT slot x → ¬ P x) : ForkMap r l root slot := by
  letI := binding r k
  have eq : ∀ x, FrozenPT slot x → (M r l)[x]? = (M r k)[x]? :=
    fun x hx => fl.frame x (.inr (.inl hx.1)) (sep x hx)
  have hi := map.high.of_agree eq
  have typed : Enabled root (stage r l) := by
    refine ⟨map.map.width,fun pa hp => ((getMemoryType_readOnly pa 0 (stage r k)).2 _
      (.of_fixedPart fl.fixed)).trans (map.map.typed pa hp),?_⟩
    rw [stage_ram]
    intro pa lo lt
    obtain ⟨p,hp⟩ := hi pa lo lt
    exact ⟨p,{hp with frozen := fun a ha j hj => (hp.frozen a ha j hj).1}⟩
  exact ⟨@Enabled.mk (binding r l) root _ typed.width typed.typed typed.high,map.low.of_agree eq,hi⟩

theorem ForkMap.still (map : ForkMap r k root slot) (st : Still r k l) : ForkMap r l root slot :=
  map.flow (P := fun _ => False) (.plain st) (fun _ _ => id)

structure WordCell (m : Ram) (a : Word) : Prop where
  loc : (0x1a00000 ≤ a.toNat ∧ a.toNat+8 ≤ 0x21a00000) ∨ (2^32 ≤ a.toNat ∧ a.toNat+8 ≤ 2^38)
  align : a.toNat % 8 = 0
  live : ∀ i < 8, (m[a + num i]?).isSome

theorem WordCell.atByte (h : WordCell m a) (lt : i < 8) :
    (a+num i).toNat = a.toNat+i := addBound (by have := h.loc; omega)

theorem WordCell.prot (h : WordCell m a) (lt : i < 8) : Protected (a + num i) := by
  right; unfold remoteByte; rw [h.atByte lt]; have := h.loc; omega

theorem WordCell.flow (h : WordCell (M r k) a) (fl : Flow r k l P) : WordCell (M r l) a :=
  ⟨h.loc,h.align,fun _ hi => fl.live _ (h.prot hi) (h.live _ hi)⟩

theorem WordCell.eq (h : WordCell (M r k) a) (fl : Flow r k l P)
    (sep : ∀ x, RangeMask a 8 x → ¬ P x) : memLoad (M r l) a 64 = memLoad (M r k) a 64 := by
  apply memLoad_eq_of_bytes
  intro i hi
  exact fl.frame _ (h.prot hi) (sep _ (by
    change RangeMask a 8 (a + num i); unfold RangeMask; rw [h.atByte hi]; omega))

theorem WordCell.access {bus : Uart.Bus} (h : WordCell bus.ram a) :
    Direct.ForkWord.Access bus (Direct.virtualAt a) a 8 := by
  unfold Direct.virtualAt
  rcases h.loc with g|g
  · exact .inl ⟨ite_eq_left (by omega),by exact ⟨by omega,by unfold ceiling; omega,h.live⟩⟩
  · exact .inr ⟨⟨ite_eq_right (by omega),g.1,g.2,fun i hi => by rw [present]; exact h.live i hi⟩,h.align⟩

theorem WordCell.load {bus : Uart.Bus} (h : WordCell bus.ram a) :
    memLoad bus a 64 = memLoad bus.ram a 64 := by
  have each : ∀ i ∈ List.range (64/8), memByte bus (a + num i) = memByte bus.ram (a + num i) := by
    intro i hi
    have ad := h.atByte (List.mem_range.mp hi)
    have := List.mem_range.mp hi; have := h.loc
    have ne : a+num i ≠ Uart.page.base + 5 := by
      intro e; rw [e] at ad
      have : 0x21a00000 ≤ (Uart.page.base + 5).toNat ∧ (Uart.page.base + 5).toNat < 2^32 := by decide
      omega
    simp only [memByte,PhysicalMemory.read,beq_iff_eq,ne,ite_false]
  unfold memLoad
  generalize (0 : Word) = init
  revert each
  induction List.range (64/8) generalizing init with
  | nil => intro; rfl
  | cons i is ih =>
    intro all
    unfold num at all
    rw [List.foldl_cons,List.foldl_cons,all i List.mem_cons_self]
    exact ih _ fun j mem => all _ (List.mem_cons_of_mem _ mem)

theorem WordCell.quiet {bus : Uart.Bus} (h : WordCell bus.ram a) (v : Word) :
    (memStore bus a v).writesRev = bus.writesRev := by
  rcases h.loc with g|g
  · exact store_quiet _ _ _ fun i hi => by
      change (a + num i).toNat < ceiling; rw [h.atByte hi]; unfold ceiling; omega
  have all : ∀ i ∈ List.range (64/8), ¬ (a+num i).toNat < Uart.page.base.toNat + Uart.page.size := by
    intro i hi; rw [h.atByte (List.mem_range.mp hi)]
    have : Uart.page.base.toNat + Uart.page.size ≤ 2^32 := by decide
    omega
  unfold num at all
  unfold memStore
  revert all
  clear h
  induction List.range (64/8) generalizing bus with
  | nil => intro; rfl
  | cons i is ih =>
    intro all
    rw [List.foldl_cons,ih (fun j mem => all _ (List.mem_cons_of_mem _ mem))]
    simp only [PhysicalMemory.write,decide_eq_false (all _ List.mem_cons_self),Bool.and_false,Bool.false_eq_true,ite_false]

private theorem retireWord {t : Cpu} {v : Word} (o : Ordinary r) (covered : r.Covered k)
    (h : @Store (binding r k) root (stage r k) t q a 64 v) (cell : WordCell (M r k) a) :
    Wrote r k root q a v := by
  letI := binding r k
  have e : EffectAt r k root t q a v := h.toWriteEdge
  have step : quietResult r k t := e.processor o.booted
  have after : ∀ x : Word, Protected x → (M r (k+1))[x]? = (memStore (M r k) a v)[x]? := by
    intro x hx
    unfold M
    rw [Device.outside o.booted covered (congrArg Prod.fst step) hx.excluded]
    change t.external.ram[x]? = _
    rw [h.ram,stage_ram]
  have keep : ∀ x, Protected x → ¬ RangeMask a 8 x → (M r (k+1))[x]? = (M r k)[x]? := by
    intro x hx ne
    rw [after x hx]
    apply memStore_getElem?_of_ne
    intro i hi eq; subst x
    apply ne; change RangeMask a 8 (a + num i); unfold RangeMask; rw [cell.atByte hi]; omega
  refine ⟨step.atNext o h.ready h.pc covered,fun j => by rw [step.next o]; exact h.regs j,
    ⟨by omega,?_,by rw [step.next o]; exact h.fixed,?_,keep,?_⟩,?_⟩
  · intro j lo hi; rw [show j = k by omega]
    constructor
    intro σ mon action sync env empty count
    apply Device.quiet sync env _ empty (count.trans (e.cpu o.booted).2.symm)
    obtain ⟨bus,link,cfg⟩ := actual o.booted r k
    have same : mon.bus.cfg = Boot.card r.world.deviceMac :=
      (congrArg NicState.cfg (sync.device.nic.symm.trans link.nic)).trans cfg
    intro mem found x hit
    rw [(e.cpu o.booted).1] at found; cases found; rw [same] at hit
    refine (memStore_getElem?_of_ne _ _ _ _ ?_).symm
    intro i hi eq; exact (cell.prot hi).excluded (eq.symm ▸ hit)
  · intro j lo hi x hx ne; rw [show j = k by omega]; exact keep x (.inl (by omega)) ne
  · intro x hx live; rw [after x hx]; exact memStore_isSome _ _ _ _ live
  · exact (memLoad_eq_of_bytes _ _ a 64 fun _ hi => after _ (cell.prot hi)).trans
      (memLoad_memStore _ _ (by decide) (by decide) v)

theorem readPageWord (o : Ordinary r) (h : Reached r k root 0x206fd0)
    (map : Direct.Mapped r k root) (cell : WordCell (M r k) a)
    (addr : reg (stage r k) 0 + (reg (stage r k) 2 <<< 3) = Direct.virtualAt a) :
    Changed r k root 0x206fd4 6 (memLoad (M r k) a 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  have seen := (b206fd0.fetch (s := stage r k) h.code).bytesAt
  rw [←h.pc] at seen
  have cell' : WordCell (stage r k).external.ram a := by rw [stage_ram]; exact cell
  let s := stage r k
  let value := fun _ : Cpu => memLoad s.external a 64
  let next := BitVec.add s.RIP 4#64
  let t := X86Proofs.afterStep s 4 fun t =>
    writeResult (dataAccess t "load") (.reg 6 : Operand 64) (value t) next
  have fix : fixedPart t = fixedPart s := fixedPart_afterStep_load s 4 6 value next
  have edge : Fetched r k root t 0x206fd4 := by
    refine ⟨?_,h.ready.change fix rfl,(afterStep_load_rip h.ready.toReady 4 (.reg 6) value next).trans
      (by unfold next s; rw [h.pc]; rfl),rfl,fix,h.covered⟩
    refine Direct.ForkWord.mov_rex_8B_memory_step (pa := a) _ h.ready map 0x48 (by decide)
      64 (.inl rfl) rfl 6 (.sib 0 (some 2) 3 .none) (by decide) rfl rfl seen (by rw [h.pc]; decide) ?_
    change Direct.ForkWord.Access _ (reg (stage r k) 0 + (reg (stage r k) 2 <<< 3) + 0#64) _ _
    rw [addr,BitVec.add_zero]; exact cell'.access
  refine Fetched.change edge o ?_ (fun j ne =>
    (AgreesExcept.afterStep_load s 4 6 value next).agree (.reg j) (by simp; exact ne) rfl)
  change (Operand.reg 6 : Operand 64).read t = _
  unfold t
  rw [Operand.read_afterStep,Operand.read_writeResult_self]
  exact cell'.load.trans (by rw [stage_ram])

theorem commitWord (o : Ordinary r) (h : Reached r k root p)
    (map : ForkMap r k root slot) (cell : WordCell (M r k) a)
    (sep : ∀ x, RangeMask a 8 x → ¬ FrozenPT slot x)
    (len : Nat) (v : Word)
    (step : letI := binding r k
      X86.Machine.step (stage r k) = some (.next (X86Proofs.afterStep (stage r k) len fun t =>
        writeResult (dataAccess t "store") (.mem a : Operand 64) v
          (BitVec.add (stage r k).RIP (num len))))) :
    Wrote r k root (p + num len) a v := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  let s := stage r k
  let next := BitVec.add s.RIP (num len)
  let t := X86Proofs.afterStep s len fun t =>
    {withNextIP (dataAccess t "store") next with external := memStore t.external a v}
  have fix : fixedPart t = fixedPart s := fixedPart_afterStep_store s len a v next
  have ram : t.external.ram = memStore s.external.ram a v := store_ram _ _ _
  have ok : Active root t := by
    refine h.ready.of_fixedPart fix ((map.low.of_agree ?_).mono (fun _ h => h.1) (Nat.le_refl _))
    intro x hx
    rw [ram,show s.external.ram = M r k from stage_ram r k]
    apply memStore_getElem?_of_ne
    intro i hi eq; subst x
    exact sep _ (by change RangeMask a 8 (a + num i); unfold RangeMask; rw [cell.atByte hi]; omega) hx
  have c : WordCell s.external.ram a := by unfold s; rw [stage_ram]; exact cell
  apply retireWord (t := t) o h.covered _ cell
  refine ⟨⟨step,ok,(afterStep_store_rip h.ready.toReady len a v next).trans
    (by unfold next s; rw [h.pc]; rfl),rfl,ram,c.quiet v,fix⟩,?_⟩
  intro j
  exact (AgreesExcept.afterStep_store s len a v next).agree (.reg j) (by simp) rfl

theorem store206fd4 (o : Ordinary r) (h : Reached r k root 0x206fd4)
    (map : ForkMap r k root slot) (cell : WordCell (M r k) a)
    (sep : ∀ x, RangeMask a 8 x → ¬ FrozenPT slot x)
    (addr : reg (stage r k) 1 + (reg (stage r k) 2 <<< 3) = Direct.virtualAt a) :
    Wrote r k root 0x206fd8 a (reg (stage r k) 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  have seen := (b206fd4.fetch (s := stage r k) h.code).bytesAt
  rw [←h.pc] at seen
  have c : WordCell (stage r k).external.ram a := by rw [stage_ram]; exact cell
  refine commitWord o h map cell sep 4 (reg (stage r k) 6) ?_
  refine Direct.ForkWord.mov_rex_89_memory_step (pa := a) _ h.ready map.map 0x48 (by decide) 64 (.inl rfl) rfl 6 (.sib 1 (some 2) 3 .none) (by decide) rfl rfl
    seen (by rw [h.pc]; decide) ?_
  change Direct.ForkWord.Access _ (reg (stage r k) 1 + (reg (stage r k) 2 <<< 3) + 0#64) _ _
  rw [addr,BitVec.add_zero]; exact c.access

theorem store20bc73 (o : Ordinary r) (h : Reached r k root 0x20bc73)
    (map : ForkMap r k root slot) (cell : WordCell (M r k) a)
    (sep : ∀ x, RangeMask a 8 x → ¬ FrozenPT slot x)
    (addr : reg (stage r k) 13 + (reg (stage r k) 15 <<< 3) = Direct.virtualAt a) :
    Wrote r k root 0x20bc7c a (0#64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  have seen := (b20bc73.fetch (s := stage r k) h.code).bytesAt
  rw [←h.pc] at seen
  have c : WordCell (stage r k).external.ram a := by rw [stage_ram]; exact cell
  refine commitWord o h map cell sep 9 0 ?_
  refine Direct.ForkWord.mov_m64_imm32_step (pa := a) _ h.ready map.map 0x4b (by decide) (.sib 13 (some 15) 3 (.d8 0)) (by decide) rfl rfl 0
    seen (by rw [h.pc]; decide) ?_
  change Direct.ForkWord.Access _ (reg (stage r k) 13 + (reg (stage r k) 15 <<< 3) + 0#64) _ _
  rw [addr,BitVec.add_zero]; exact c.access

theorem store20bca2 (o : Ordinary r) (h : Reached r k root 0x20bca2)
    (map : ForkMap r k root slot) (cell : WordCell (M r k) a)
    (sep : ∀ x, RangeMask a 8 x → ¬ FrozenPT slot x)
    (addr : reg (stage r k) 13 + (reg (stage r k) 15 <<< 3) = Direct.virtualAt a) :
    Wrote r k root 0x20bca7 a (reg (stage r k) 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  have seen := (b20bca2.fetch (s := stage r k) h.code).bytesAt
  rw [←h.pc] at seen
  have c : WordCell (stage r k).external.ram a := by rw [stage_ram]; exact cell
  refine commitWord o h map cell sep 5 (reg (stage r k) 0) ?_
  refine Direct.ForkWord.mov_rex_89_memory_step (pa := a) _ h.ready map.map 0x4b (by decide) 64 (.inl rfl) rfl 0 (.sib 13 (some 15) 3 (.d8 0)) (by decide) rfl rfl
    seen (by rw [h.pc]; decide) ?_
  change Direct.ForkWord.Access _ (reg (stage r k) 13 + (reg (stage r k) 15 <<< 3) + 0#64) _ _
  rw [addr,BitVec.add_zero]; exact c.access

theorem store20bd03 (o : Ordinary r) (h : Reached r k root 0x20bd03)
    (map : ForkMap r k root slot) (cell : WordCell (M r k) a)
    (sep : ∀ x, RangeMask a 8 x → ¬ FrozenPT slot x)
    (addr : reg (stage r k) 1 + (reg (stage r k) 3 <<< 3) = Direct.virtualAt a) :
    Wrote r k root 0x20bd0b a (0#64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  have seen := (b20bd03.fetch (s := stage r k) h.code).bytesAt
  rw [←h.pc] at seen
  have c : WordCell (stage r k).external.ram a := by rw [stage_ram]; exact cell
  refine commitWord o h map cell sep 8 0 ?_
  refine Direct.ForkWord.mov_m64_imm32_step (pa := a) _ h.ready map.map 0x48 (by decide) (.sib 1 (some 3) 3 .none) (by decide) rfl rfl 0
    seen (by rw [h.pc]; decide) ?_
  change Direct.ForkWord.Access _ (reg (stage r k) 1 + (reg (stage r k) 3 <<< 3) + 0#64) _ _
  rw [addr,BitVec.add_zero]; exact c.access

theorem store20bd6c (o : Ordinary r) (h : Reached r k root 0x20bd6c)
    (map : ForkMap r k root slot) (cell : WordCell (M r k) a)
    (sep : ∀ x, RangeMask a 8 x → ¬ FrozenPT slot x)
    (addr : reg (stage r k) 1 + (reg (stage r k) 3 <<< 3) = Direct.virtualAt a) :
    Wrote r k root 0x20bd70 a (reg (stage r k) 14) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  have seen := (b20bd6c.fetch (s := stage r k) h.code).bytesAt
  rw [←h.pc] at seen
  have c : WordCell (stage r k).external.ram a := by rw [stage_ram]; exact cell
  refine commitWord o h map cell sep 4 (reg (stage r k) 14) ?_
  refine Direct.ForkWord.mov_rex_89_memory_step (pa := a) _ h.ready map.map 0x4c (by decide) 64 (.inl rfl) rfl 6 (.sib 1 (some 3) 3 .none) (by decide) rfl rfl
    seen (by rw [h.pc]; decide) ?_
  change Direct.ForkWord.Access _ (reg (stage r k) 1 + (reg (stage r k) 3 <<< 3) + 0#64) _ _
  rw [addr,BitVec.add_zero]; exact c.access

end Channel
end JobChannel.HTTPS.Agent.Low
