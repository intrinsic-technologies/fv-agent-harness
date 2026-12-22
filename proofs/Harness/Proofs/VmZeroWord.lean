import Harness.Proofs.VmLoopOps
import Harness.Proofs.VmWide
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

open X86Proofs.CFG X86Proofs.Lift _root_.JobChannel.HTTPS.Agent.Low.Direct

structure PhysPage (mem : Ram) (a : Word) : Prop where
  lo : 2^32 ≤ a.toNat
  hi : a.toNat + 4096 ≤ 2^38
  align : a.toNat % 4096 = 0
  live : ∀ i < 4096, (mem[a + num i]?).isSome

theorem PhysPage.addr {mem : Ram} (page : PhysPage mem a) (lt : i < 4096) :
    (a + num i).toNat = a.toNat+i := by
  have := page.hi
  rw [BitVec.toNat_add,Transfer.wordNat (by omega),Nat.mod_eq_of_lt (by omega)]

theorem PhysPage.move {mem mem' : Ram} (page : PhysPage mem a) (eq : High mem' mem) :
    PhysPage mem' a := by
  refine ⟨page.lo,page.hi,page.align,?_⟩
  intro j hj
  have := page.lo
  rw [eq _ (.inr (by rw [page.addr hj]; omega))]
  exact page.live j hj

private theorem silentWord (m : Uart.Bus) (a : Word) (far : ∀ i < 8, 2^32 ≤ (a + num i).toNat) :
    (memStore m a (0 : Word)).writesRev = m.writesRev := by
  unfold memStore
  have all : ∀ i ∈ List.range (64/8), 2^32 ≤ (a + BitVec.ofNat 64 i).toNat :=
    fun i mem => far i (List.mem_range.mp mem)
  revert all
  induction List.range (64/8) generalizing m with
  | nil => intro; rfl
  | cons i is ih =>
    intro all
    rw [List.foldl_cons,ih _ (fun j mem => all j (List.mem_cons_of_mem _ mem))]
    have lt : ¬(a + BitVec.ofNat 64 i).toNat < Uart.page.base.toNat + Uart.page.size :=
      Nat.not_lt_of_ge (Nat.le_trans (by decide) (all i List.mem_cons_self))
    simp only [PhysicalMemory.write,decide_eq_false lt,Bool.and_false,Bool.false_eq_true,ite_false]

private theorem storeUpper (h : Reached r k root 0x206f70) (map : Direct.Mapped r k root)
    (addr : R r k 0 + (R r k 1 <<< 3) + 0 = a + directOffset)
    (lo : 2^32 ≤ a.toNat) (hi : a.toNat + 8 ≤ 2^38) (fit : a.toNat % 8 = 0)
    (live : ∀ i < 8, ((M r k)[a + num i]?).isSome) :
    ∃ t, @Store (binding r k) root (stage r k) t 0x206f78 a 64 0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  have far (j : Nat) (lt : j < 8) : 2^32 ≤ (a + num j).toNat := by
    rw [BitVec.toNat_add,Transfer.wordNat (by omega),Nat.mod_eq_of_lt (by omega)]; omega
  have safe : Safe a 8 := by
    intro j lt hit
    have sep := far j lt
    have top : (a + num j).toNat < 0x21a00000 := hit.2
    omega
  have ok : Span (stage r k).external (a + directOffset) a 8 := by
    refine ⟨rfl,lo,hi,?_⟩
    intro j lt
    rw [present,stage_ram]; exact live j lt
  have fits : (a + directOffset).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]
    rw [show directOffset.toNat = 0xffff800000000000 from rfl]
    omega
  let s := stage r k
  let next := BitVec.add s.RIP 8#64
  let t := X86Proofs.afterStep s 8 fun t =>
    {withNextIP (dataAccess t "store") next with external := memStore t.external a (0 : Word)}
  have fix : fixedPart t = fixedPart s := fixedPart_afterStep_store s 8 a (0 : Word) next
  refine ⟨t,⟨⟨zeroWordOp h map addr ok fits,h.ready.afterStore (0 : Word) safe fix rfl,
    (afterStep_store_rip h.ready.toReady 8 a (0 : Word) next).trans
      (by unfold next s; rw [h.pc]; rfl),rfl,store_ram _ _ _,silentWord _ _ far,fix⟩,?_⟩⟩
  intro j
  exact (AgreesExcept.afterStep_store s 8 a (0 : Word) next).agree (.reg j) (by simp) rfl

theorem mappedMove {A : Nat → Prop} (map : Direct.Mapped r k root) (tr : Trail r k l A)
    (ctrl : fixedPart (stage r l) = fixedPart (stage r k))
    (off : ∀ x, TableBytes c6iMetalLayout x → ¬ A x.toNat) : Direct.Mapped r l root := by
  letI := binding r k
  have update : Enabled root (stage r l) := Enabled.keep map ctrl (by
    intro x hx
    rw [stage_ram,stage_ram]
    exact tr.byte _ (.inr (.inl hx)) (off x hx))
  exact @Enabled.mk (binding r l) root _ update.width update.typed update.high

theorem zeroWord (o : Ordinary r) (h : Here r k root 0x206f70) (map : Direct.Mapped r k root)
    (page : PhysPage (M r k) a) (lt : i < 512)
    (ax : R r k 0 = a + directOffset) (cx : R r k 1 = num i) :
    let pa := a + num (i*8)
    Write r k root 0x206f78 pa (0 : Word) ∧ Direct.Mapped r (k+1) root ∧ PhysPage (M r (k+1)) a ∧
    ∀ j < 8, (M r (k+1))[pa + num j]? = some 0 := by
  letI := binding r k
  let pa := a + num (i*8)
  have lo := page.lo
  have hi := page.hi
  have align := page.align
  have atPa : pa.toNat = a.toNat+i*8 := page.addr (by omega)
  have plus (j : Nat) : pa + num j = a + num (i*8+j) := by
    rw [←Transfer.num_add,←BitVec.add_assoc]
  have far (j : Nat) (lt : j < 8) : remoteByte (pa + num j) :=
    .inr (by rw [plus,page.addr (by omega)]; omega)
  have addr : R r k 0 + (R r k 1 <<< 3) + 0 = pa + directOffset := by
    rw [ax,cx,(vaOffset i (by omega)).2.2.2,BitVec.add_assoc a directOffset,
      BitVec.add_comm directOffset,←BitVec.add_assoc]
    exact BitVec.add_zero _
  obtain ⟨t,st⟩ := storeUpper h.dest map addr (by omega) (by omega) (by omega)
    (by intro j hj; rw [plus]; exact page.live _ (by omega))
  have eff : EffectAt r k root t 0x206f78 pa (0 : Word) := st.toWriteEdge
  have res : quietResult r k t := eff.processor o.booted
  have fixed : fixedPart (stage r (k+1)) = fixedPart (stage r k) := by rw [res.next o]; exact st.fixed
  have next (x : Word) (hx : region x) : (M r (k+1))[x]? = (memStore (M r k) pa (0 : Word))[x]? := by
    rcases hx with low|high
    · exact eff.after o.booted h.dest.covered low
    unfold M
    rw [Device.outside o.booted h.dest.covered (congrArg Prod.fst (eff.processor o.booted)) high.excluded]
    change t.external.ram[x]? = _
    rw [st.ram,stage_ram]
  have tr : Trail r k (k+1) (area pa 8) := by
    apply one (deviceQuiet o.booted eff far) _ (.ofFixed fixed)
    intro x hx miss
    rw [next x hx]
    refine memStore_getElem?_of_ne _ _ _ _ ?_
    intro j hj eq
    have pos : (pa + num j).toNat = a.toNat+(i*8+j) := by rw [plus,page.addr (by omega)]
    change pa + num j = x at eq
    rw [eq] at pos
    exact miss (by unfold area; omega)
  have off (x : Word) (hx : TableBytes c6iMetalLayout x) : ¬area pa 8 x.toNat := by
    have top : x.toNat < 0x21a00000 := hx.2
    unfold area; omega
  have bank' : Bank r (k+1) := by
    refine ⟨?_,fun b hb => (h.bank.tables b hb).of_agree (fun x hx => tr.byte _ (.inr (.inl hx)) (off x hx))⟩
    intro x hx
    rw [next x (.inl (by unfold schedulerByte at hx; omega))]
    exact memStore_isSome _ _ _ _ (h.bank.live x hx)
  refine ⟨⟨⟨⟨res.atNext o st.ready st.pc h.dest.covered,bank'⟩,tr⟩,fixed,?_,?_⟩,mappedMove map tr fixed off,
    ⟨lo,hi,align,?_⟩,?_⟩
  · refine Eq.trans (loadEq _ _ ?_) (memLoad_memStore (M r k) pa (by decide) (by decide) (0 : Word))
    intro j lt
    exact next _ (.inr (far j lt))
  · intro j
    unfold R
    rw [res.next o]
    exact st.regs j
  · intro j hj
    rw [next _ (.inr (.inr (by rw [page.addr hj]; omega)))]
    exact memStore_isSome _ _ _ _ (page.live j hj)
  · intro j hj
    rw [next _ (.inr (far j hj))]
    have zero : ∀ j : Fin 8, storedByte (0 : Word) j.val = 0 := by decide
    exact (memStore_getElem?_self _ _ _ (by decide) j hj).trans (congrArg some (zero ⟨j,hj⟩))

end VmClock
end JobChannel.HTTPS.Agent.Low
