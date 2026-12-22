import X86Proofs.Instructions.Cmp.Generated.MR.Triple
import X86Proofs.Instructions.Sar.Generated.R.Triple
import X86Proofs.Instructions.Imul.Generated.RR.Triple
import X86Proofs.Instructions.Nop.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import Harness.Proofs.FdConfinement
import Harness.Proofs.SchedOps
import Harness.Proofs.ProbePages
import Harness.Proofs.TransferAddressOps
import Harness.Proofs.TransferCopyOps

set_option autoImplicit false
set_option maxHeartbeats 3200000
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
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (load32LowStep store32ImmStep cmpMem64Step)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)

variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}

private theorem b205620 : Slice 0x205620 [0x55] := by constructor; decide; decide; kernel_rfl
private theorem b205621 : Slice 0x205621 [0x48, 0x89, 0xe5] := by constructor; decide; decide; kernel_rfl
private theorem b205624 : Slice 0x205624 [0xb8, 0x10, 0xd2, 0x20, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b205629 : Slice 0x205629 [0x48, 0x89, 0xf9] := by constructor; decide; decide; kernel_rfl
private theorem b20562c : Slice 0x20562c [0x48, 0x29, 0xc1] := by constructor; decide; decide; kernel_rfl
private theorem b20562f : Slice 0x20562f [0x48, 0xc1, 0xf9, 0x04] := by constructor; decide; decide; kernel_rfl
private theorem b205633 : Slice 0x205633 [0x48, 0xb8, 0x09, 0xee, 0x23, 0xb8, 0x8f, 0xe0, 0x3e, 0x82] := by constructor; decide; decide; kernel_rfl
private theorem b20563d : Slice 0x20563d [0x48, 0x0f, 0xaf, 0xc1] := by constructor; decide; decide; kernel_rfl
private theorem b205641 : Slice 0x205641 [0x89, 0xc1] := by constructor; decide; decide; kernel_rfl
private theorem b205643 : Slice 0x205643 [0x48, 0x8b, 0x14, 0xcd, 0x20, 0xd1, 0x20, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20564b : Slice 0x20564b [0x48, 0x8d, 0xb2, 0x00, 0x30, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b205652 : Slice 0x205652 [0x49, 0x89, 0xf0] := by constructor; decide; decide; kernel_rfl
private theorem b205655 : Slice 0x205655 [0x49, 0xc1, 0xe8, 0x20] := by constructor; decide; decide; kernel_rfl
private theorem b205659 : Slice 0x205659 [0x48, 0xb9, 0x00, 0x30, 0x00, 0x00, 0x00, 0x80, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b205663 : Slice 0x205663 [0x48, 0x01, 0xd1] := by constructor; decide; decide; kernel_rfl
private theorem b205666 : Slice 0x205666 [0x4d, 0x85, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b205669 : Slice 0x205669 [0x48, 0x0f, 0x44, 0xce] := by constructor; decide; decide; kernel_rfl
private theorem b20566d : Slice 0x20566d [0x31, 0xd2] := by constructor; decide; decide; kernel_rfl
private theorem b20566f : Slice 0x20566f [0x90] := by constructor; decide; decide; kernel_rfl
private theorem b205670 : Slice 0x205670 [0x48, 0xc7, 0x04, 0xd1, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b205678 : Slice 0x205678 [0x48, 0xff, 0xc2] := by constructor; decide; decide; kernel_rfl
private theorem b20567b : Slice 0x20567b [0x48, 0x81, 0xfa, 0x00, 0x80, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b205682 : Slice 0x205682 [0x75, 0xec] := by constructor; decide; decide; kernel_rfl
private theorem b205684 : Slice 0x205684 [0x48, 0xc7, 0x87, 0xf8, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20568f : Slice 0x20568f [0x39, 0x05, 0x5b, 0x7b, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b205695 : Slice 0x205695 [0x75, 0x0d] := by constructor; decide; decide; kernel_rfl
private theorem b205697 : Slice 0x205697 [0x48, 0x8b, 0xbf, 0xd8, 0x02, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20569e : Slice 0x20569e [0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b20569f : Slice 0x20569f [0xe9, 0x48, 0x1e, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2056a4 : Slice 0x2056a4 [0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b2056a5 : Slice 0x2056a5 [0xc3] := by constructor; decide; decide; kernel_rfl

open Sched (R M D Slot)
open Transfer (ptBase)
variable {slot : Fin 16} {a p x : Word} {s t : Cpu} {n j : Nat}

def UserLeaves (slot : Slot) (x : Word) := RangeMask (ptBase slot) 0x40000 x
def Spine (slot : Slot) (x : Word) := TableBytes c6iMetalLayout x ∧ ¬ UserLeaves slot x
def Leaf (slot : Slot) (j : Nat) := ptBase slot + num (8*j)

theorem unmapPtNat (slot : Slot) : (ptBase slot).toNat = 0x1c13000 + slot.val*0x48000 := by
  revert slot; decide

theorem leafNat (slot : Slot) (hj : j < 32768) :
    (Leaf slot j).toNat = (ptBase slot).toNat + 8*j := by
  have := unmapPtNat slot
  unfold Leaf num
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem leavesProtected (h : UserLeaves slot x) : Protected x := by
  have := unmapPtNat slot
  unfold UserLeaves RangeMask at h
  exact .inr (.inl ⟨by omega,by omega⟩)

section
variable [Bindings]

private structure Stable (root : Word) (slot : Slot) (s : Cpu) : Prop where
  active : Active root s
  stable : LowTables (Spine slot) root ceiling s.external.ram

private theorem Stable.change (h : Stable root slot s)
    (f : fixedPart t = fixedPart s) (eq : t.external = s.external) : Stable root slot t :=
  ⟨h.active.change f eq,by rw [eq]; exact h.stable⟩

private theorem Stable.store (h : Stable root slot s) (v : BitVec n)
    (safe : ∀ j < n/8, UserLeaves slot (a + BitVec.ofNat 64 j))
    (f : fixedPart t = fixedPart s) (eq : t.external = memStore s.external a v) :
    Stable root slot t := by
  have st : LowTables (Spine slot) root ceiling t.external.ram := by
    apply h.stable.of_agree
    intro x hx
    rw [eq,store_ram]
    exact memStore_getElem?_of_ne _ _ _ _ (fun j hj he => hx.2 (he ▸ safe j hj))
  exact ⟨h.active.of_fixedPart f (st.mono (fun _ e => e.1) (Nat.le_refl _)),st⟩

@[instance_reducible] private def leafFetch (root : Word) (slot : Slot) : MemoryModel Uart.Bus where
  toMemoryLayout := layout
  ModelReady s := Stable root slot s
  FetchReady s := Active root s
  modelReady_of_fixedPart h f mem := h.change f mem
  modelReady_fetchReady h := h.active.change rfl rfl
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

@[instance_reducible] private def leafData (root : Word) (slot : Slot) :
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
    modelReady_dataReady := fun h => h.active
    dataReady_of_fixedPart := fun h f eq => h.change f eq
    modelReady_segments := fun h useStack => by
      have h : Active root _ := h.active
      cases useStack
      · exact ⟨h.dsCode,h.dsData⟩
      · exact ⟨h.ssCode,h.ssData⟩
    StoreSafe := fun a n => ∀ j < n, UserLeaves slot (a + BitVec.ofNat 64 j)
    modelReady_memStore := fun _ _ v h _ safe f eq => Stable.store h v safe f eq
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

private theorem leafStore {C : Prop} (h : At root s 0x205670 C)
    (st : LowTables (Spine slot) root ceiling s.external.ram)
    (addr : reg s 1 + (reg s 2 <<< 3) + 0 = a) (mem : Backed s.external.ram a 8)
    (safe : ∀ j < 8, UserLeaves slot (a + BitVec.ofNat 64 j)) :
    ∃ t, Store root s t 0x205678 a (0#64) := by
  letI : MemoryLayout Uart.Bus := layout
  letI := leafFetch root slot
  letI := leafData root slot
  have ready : ReadyToStep s := ⟨h.ready.cpu,h.ready.running,h.ready.decoder,h.ready,st⟩
  let am := AddrMode.sib 1 (some 2) 3 .none
  have part : Slice 0x205670 (0x48 :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 0)) := by
    rw [show (0x48 :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 0)) = [0x48,0xc7,4,0xd1,0,0,0,0] by unfold am; decide]
    exact b205670
  have here := part.fetch (s := s) h.code
  have eq : storeAddrAt 0x205670 am 8 s = a := addr
  have pre : DataStorePre 0x205670 (storeAddrAt 0x205670 am 8) 8 s := by
    refine ⟨h.pc,?_⟩
    rw [eq]
    exact ⟨mem.limit,mem,safe⟩
  obtain ⟨u,step,next,e⟩ := mov_m64_imm32_effect_step_data 0x205670 0x48 (by decide) am
    (by decide) rfl rfl 0 s ready here pre
  have exactMem : u.external = memStore s.external a 0#64 := by
    rw [←eq]
    exact (mov_m64_imm32_effect_exact_data 0x205670 0x48 (by decide) am
      (by decide) rfl rfl 0 s ready here pre u step).trans (Lift.applyWrites_mem_external _ _ _)
  have stable : Stable root slot u := next.model
  refine ⟨u,⟨⟨step,stable.active,e.rip,exactMem,by rw [exactMem,store_ram],
    by rw [exactMem,store_quiet _ _ _ (fun _ lt => mem.low lt)],e.agrees.rest⟩,?_⟩⟩
  exact fun z => e.agrees.agree (.reg z) (by simp [movM64Imm32Effect]) rfl
end

structure UnmapBank (r : KernelRun) (k : Nat) (slot : Slot) : Prop where
  ram : ∀ x : Word, Sched.schedulerByte x.toNat → ((M r k)[x]?).isSome
  spine : ∀ a, Sched.IsRoot a → LowTables (Spine slot) a ceiling (M r k)
  leaves : ∀ x, UserLeaves slot x → ((M r k)[x]?).isSome

theorem UnmapBank.bank (b : UnmapBank r k slot) : Sched.Bank r k :=
  ⟨b.ram,fun a ok => (b.spine a ok).mono (fun _ e => e.1) (Nat.le_refl _)⟩

theorem UnmapBank.flow (b : UnmapBank r k slot) (fl : Flow r k l P)
    (safe : ∀ x, P x → ¬ Spine slot x) : UnmapBank r l slot := by
  refine ⟨?_,fun a ok => (b.spine a ok).of_agree ?_,fun x h => fl.live x (leavesProtected h) (b.leaves x h)⟩
  · intro x h
    have h' := b.ram x h
    unfold Sched.schedulerByte at h
    exact fl.live x (.inl (by omega)) h'
  · intro x hx
    exact fl.frame x (.inr (.inl hx.1)) (fun w => safe x w hx)

private theorem leafRange (hj : j < 32768) (hx : RangeMask (Leaf slot j) 8 x) : UserLeaves slot x := by
  unfold RangeMask at hx
  unfold UserLeaves RangeMask
  have := leafNat slot hj
  omega

private theorem storeLeafStep (o : Ordinary r) (h : Reached r k root 0x205670)
    (b : UnmapBank r k slot) (rt : Sched.IsRoot root)
    (cx : R r k 1 = ptBase slot) (dx : R r k 2 = num j) (hj : j < 32768) :
    Reached r (k+1) root 0x205678 ∧ (∀ z, R r (k+1) z = R r k z) ∧
    Flow r k (k+1) (RangeMask (Leaf slot j) 8) ∧ D r (k+1) (Leaf slot j) 64 = 0 := by
  letI := binding r k
  have st : LowTables (Spine slot) root ceiling (stage r k).external.ram := by
    rw [stage_ram]; exact b.spine root rt
  have addr : reg (stage r k) 1 + (reg (stage r k) 2 <<< 3) + 0 = Leaf slot j := by
    unfold R at cx dx
    rw [cx,dx]
    erw [BitVec.add_zero]
    unfold Leaf num
    rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 3 = BitVec.ofNat 64 8 from rfl,
      ←BitVec.ofNat_mul,Nat.mul_comm j]
  have pos := unmapPtNat slot
  have bn := leafNat slot hj
  have mask (i : Nat) (hi : i < 8) : RangeMask (Leaf slot j) 8 (Leaf slot j + BitVec.ofNat 64 i) := by
    unfold RangeMask
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have backing : Backed (stage r k).external.ram (Leaf slot j) 8 := by
    rw [stage_ram]
    exact ⟨by omega,by unfold ceiling; omega,fun i hi => b.leaves _ (leafRange hj (mask i hi))⟩
  obtain ⟨cpu,u⟩ := leafStore h st addr backing (fun i hi => leafRange hj (mask i hi))
  have eff : EffectAt r k root cpu 0x205678 (Leaf slot j) 0#64 := u.toWriteEdge
  have qr : quietResult r k cpu := eff.processor o.booted
  have after (x : Word) (hx : Protected x) :
      (M r (k+1))[x]? = (memStore (M r k) (Leaf slot j) 0#64)[x]? := by
    unfold M
    rw [Device.outside o.booted h.covered (congrArg Prod.fst (eff.processor o.booted)) hx.excluded]
    change cpu.external.ram[x]? = _
    rw [u.ram,stage_ram]
  have frame (x : Word) (hx : Protected x) (miss : ¬ RangeMask (Leaf slot j) 8 x) :
      (M r (k+1))[x]? = (M r k)[x]? := by
    rw [after x hx]
    exact memStore_getElem?_of_ne _ _ _ _ fun i hi eq => miss (eq ▸ mask i hi)
  refine ⟨qr.atNext o u.ready u.pc h.covered,fun z => by unfold R; rw [qr.next o]; exact u.regs z,
    ⟨by omega,?_,?_,?_,frame,?_⟩,?_⟩
  · intro t lo hi
    rw [show t = k by omega]
    constructor
    intro σ m action sync env empty count
    apply Device.quiet sync env _ empty (count.trans (eff.cpu o.booted).2.symm)
    obtain ⟨bus,link,cfg⟩ := actual o.booted r k
    have same : m.bus.cfg = Boot.card r.world.deviceMac :=
      (congrArg NicState.cfg (sync.device.nic.symm.trans link.nic)).trans cfg
    intro mem found x hit
    rw [(eff.cpu o.booted).1] at found
    cases found
    rw [same] at hit
    refine (memStore_getElem?_of_ne _ _ _ _ ?_).symm
    intro i hi eq
    exact (leavesProtected (leafRange hj (mask i hi))).excluded (eq.symm ▸ hit)
  · rw [qr.next o]; exact u.fixed
  · intro t lo hi x low ne
    rw [show t = k by omega]
    exact frame x (.inl (by omega)) ne
  · intro x hx live
    rw [after x hx]
    exact memStore_isSome _ _ _ _ live
  · exact (memLoad_eq_of_bytes _ (memStore (M r k) (Leaf slot j) 0#64) _ 64
      (fun i hi => after _ (leavesProtected (leafRange hj (mask i hi))))).trans
        (memLoad_memStore _ _ (by decide) (by decide) _)

def ClearedLeaves (m : Ram) (slot : Slot) (n : Nat) :=
  ∀ j < n, memLoad m (Leaf slot j) 64 = 0

theorem keepLeaves (fl : Flow r k l P) (off : ∀ x, P x → ¬ UserLeaves slot x)
    (clear : ClearedLeaves (M r k) slot 32768) : ClearedLeaves (M r l) slot 32768 := by
  intro j hj
  refine Eq.trans ?_ (clear j hj)
  apply memLoad_eq_of_bytes
  intro i hi
  have := leafNat slot hj
  have := unmapPtNat slot
  have inside : UserLeaves slot (Leaf slot j + BitVec.ofNat 64 i) := by
    apply leafRange hj
    unfold RangeMask
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  exact fl.frame _ (leavesProtected inside) (fun hit => off _ hit inside)

theorem clearLeafLoop (o : Ordinary r) (h : Reached r k root 0x205670)
    (b : UnmapBank r k slot) (rt : Sched.IsRoot root)
    (cx : R r k 1 = ptBase slot) (dx : R r k 2 = 0) (n : Nat) (hn : n ≤ 32768) :
    let l := k + 4*n
    Reached r l root (if n = 32768 then 0x205684 else 0x205670) ∧
    R r l 2 = num n ∧ (∀ z, z ≠ 2 → R r l z = R r k z) ∧
    Flow r k l (UserLeaves slot) ∧ ClearedLeaves (M r l) slot n := by
  induction n with
  | zero => exact ⟨h,dx,fun _ _ => rfl,.refl,fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨hl,ix,keep,fl,clear⟩ := ih (by omega)
    rw [ite_eq_right (by omega : n ≠ 32768)] at hl
    have bank := b.flow fl (fun _ w st => st.2 w)
    obtain ⟨d1,r1,f1,v1⟩ := storeLeafStep o hl bank rt ((keep 1 (by decide)).trans cx) ix (by omega)
    have inc := inc64Step o d1 0x48 0xc2 (by decide) rfl rfl b205678
    have dx2 : R r (k+4*n+2) 2 = num (n+1) := inc.val.trans (by
      change R r (k+4*n+1) 2 + num 1 = _
      rw [r1,ix,num_add])
    obtain ⟨cmp,f⟩ := cmp64Imm32Step o inc.dest 0x48 0xfa 0x8000 (by decide) rfl rfl b20567b
    have cond : cc (stage r (k+4*n+3)) 5 = decide (n+1 ≠ 32768) := by
      rw [cc,f,cmpNe]
      change decide ((R r (k+4*n+2) 2).toNat ≠ 32768) = _
      rw [dx2,Transfer.wordNat (by omega)]
    have br := cond8 o cmp.dest 5 0xec _ cond b205682 (by decide)
    have st := (inc.still.trans cmp.still).trans br.still
    have more := (f1.trans (.plain st)).allow (Q := UserLeaves slot) (fun _ => leafRange (by omega))
    dsimp only
    rw [show k+4*(n+1) = k+4*n+4 by omega]
    refine ⟨?_,(br.regs 2).trans ((cmp.regs 2).trans dx2),?_,fl.trans more,?_⟩
    · have d := br.dest
      by_cases last : n+1 = 32768
      · rw [ite_eq_left last]; rw [decide_eq_false (fun ne => ne last)] at d; exact d
      · rw [ite_eq_right last]; rw [decide_eq_true last] at d; exact d
    · exact fun z ne => (br.regs z).trans ((cmp.regs z).trans ((inc.other z ne).trans
        ((r1 z).trans (keep z ne))))
    · intro j hj
      have bj := leafNat slot (j := j) (by omega)
      have bn := leafNat slot (j := n) (by omega)
      have pos := unmapPtNat slot
      have eq : D r (k+4*n+4) (Leaf slot j) 64 = D r (k+4*n+1) (Leaf slot j) 64 := by
        apply memLoad_eq_of_bytes
        intro i hi
        apply st.high.ram
        left
        rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
        omega
      refine eq.trans ?_
      by_cases last : j = n
      · subst j; exact v1
      refine Eq.trans ?_ (clear j (by omega))
      apply memLoad_eq_of_bytes
      intro i hi
      apply f1.frame
      · right; left
        rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
        omega
      · unfold RangeMask
        rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
        omega

theorem subProcBase (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0x48,0x29,0xc1]) :
    Changed r k root (p+3) 1 (R r k 1 - R r k 0) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+3)
    (sub_r64_r64_effect_step p 0x48 0xc1 (by decide) rfl)
    (sub_r64_r64_effect_exact p 0x48 0xc1 (by decide) rfl) h.pc part rfl rfl
  exact Fetched.change step o e.writes fun z ne =>
    e.agrees.agree (.reg z) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem scaleDown (o : Ordinary r) (h : Reached r k root 0x20562f) :
    Changed r k root 0x205633 1 ((R r k 1).sshiftRight 4) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x205633
    (sar_r64_imm8_effect_step 0x20562f 0x48 0xf9 4 (by decide) rfl rfl)
    (sar_r64_imm8_effect_exact 0x20562f 0x48 0xf9 4 (by decide) rfl rfl) h.pc b20562f rfl rfl
  exact Fetched.change step o e.writes fun z ne =>
    e.agrees.agree (.reg z) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem recoverSlot (o : Ordinary r) (h : Reached r k root 0x20563d) :
    Changed r k root 0x205641 0 (BitVec.ofInt 64 ((R r k 0).toInt * (R r k 1).toInt)) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x205641
    (imul_r64_r64_effect_step 0x20563d 0x48 (by decide) 0xc1 rfl)
    (imul_r64_r64_effect_exact 0x20563d 0x48 (by decide) 0xc1 rfl) h.pc b20563d rfl rfl
  exact Fetched.change step o e.writes fun z ne =>
    e.agrees.agree (.reg z) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem unmapNop (o : Ordinary r) (h : Reached r k root 0x20566f) :
    Retained r k root 0x205670 := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x205670 (nop_effect_step 0x20566f)
    (nop_effect_exact 0x20566f) h.pc b20566f rfl rfl
  exact Fetched.keep step o fun z => e.agrees.agree (.reg z) (by simp) rfl

theorem cmpMR32 (o : Ordinary r) (h : Reached r k root p)
    (src : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0)
    (part : Slice p (0x39 :: am.modrm src :: am.tail))
    (eq : am.addr (stage r k) (p + num (2 + am.tail.length)) = a)
    (rd : Backed (M r k) a 4) :
    Retained r k root (p + num (2 + am.tail.length)) ∧
    flags (stage r (k+1)) = cmpSpec (memLoad (M r k) a 32) (lo (stage r k) (gprNumber 0 0 src)) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [←eq] at rd ⊢
  have b := rd.busData
  obtain ⟨t, step, e⟩ := plain h (p + num (2 + am.tail.length))
    (cmp_m32_r32_effect_step_data p src am hv hx hb)
    (cmp_m32_r32_effect_exact_data p src am hv hx hb)
    ⟨h.pc,b.limit,b⟩ part rfl rfl
  refine ⟨Fetched.keep step o (fun z => e.agrees.agree (.reg z) (by simp) rfl), ?_⟩
  rw [(Fetched.result step o).next o]
  have z : flags t = cmpSpec (memLoad (stage r k).external (am.addr (stage r k) (p + num (2 + am.tail.length))) 32) (lo (stage r k) (gprNumber 0 0 src)) := exactFlags e.flags
  change flags t = _
  rw [z, Backed.load (n := 32) b, stage_ram]

theorem cmpMR32Rex (o : Ordinary r) (h : Reached r k root p)
    (rex : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (src : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB)
    (part : Slice p (rex :: 0x39 :: am.modrm src :: am.tail))
    (eq : am.addr (stage r k) (p + num (3 + am.tail.length)) = a)
    (rd : Backed (M r k) a 4) :
    Retained r k root (p + num (3 + am.tail.length)) ∧
    flags (stage r (k+1)) = cmpSpec (memLoad (M r k) a 32) (lo (stage r k) (gprNumber 0 (rexR rex.toBitVec) src)) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [←eq] at rd ⊢
  have b := rd.busData
  obtain ⟨t, step, e⟩ := plain h (p + num (3 + am.tail.length))
    (cmp_m32_r32_rex_effect_step_data p rex hrex src am hv hx hb)
    (cmp_m32_r32_rex_effect_exact_data p rex hrex src am hv hx hb)
    ⟨h.pc,b.limit,b⟩ part rfl rfl
  refine ⟨Fetched.keep step o (fun z => e.agrees.agree (.reg z) (by simp) rfl), ?_⟩
  rw [(Fetched.result step o).next o]
  have z : flags t = cmpSpec (memLoad (stage r k).external (am.addr (stage r k) (p + num (3 + am.tail.length))) 32) (lo (stage r k) (gprNumber 0 (rexR rex.toBitVec) src)) := exactFlags e.flags
  change flags t = _
  rw [z, Backed.load (n := 32) b, stage_ram]

def slotEntry (slot : Slot) := (num slot.val <<< 3) + 0x20d120

theorem slotEntryNat (slot : Slot) : (slotEntry slot).toNat = 0x20d120 + 8*slot.val := by
  revert slot; decide

private theorem mulIndex (slot : Slot) :
    BitVec.ofInt 64 ((0x823ee08fb823ee09#64).toInt *
      ((Sched.proc slot - 0x20d210).sshiftRight 4).toInt) = num slot.val := by
  revert slot; decide

private theorem unmapIndex (o : Ordinary r) (h : Reached r k root 0x205624)
    (di : R r k 7 = Sched.proc slot) (live : LiveTables (M r k))
    (entry : D r k (slotEntry slot) 64 = c6iMetalLayout.slotPml4 slot) :
    Reached r (k+17) root 0x205670 ∧ Still r k (k+17) ∧
    R r (k+17) 0 = num slot.val ∧ R r (k+17) 1 = ptBase slot ∧ R r (k+17) 2 = 0 ∧
    (∀ z, z ≠ 0 → z ≠ 1 → z ≠ 2 → z ≠ 6 → z ≠ 8 → R r (k+17) z = R r k z) := by
  have u1 := mov32Imm32Step o h 0xb8 (by unfold MovImmOpcode; decide) 0x20d210 b205624
  have u2 := mov64RRStep o u1.dest 0x48 0xf9 (by decide) rfl b205629
  have u3 := subProcBase o u2.dest b20562c
  have u4 := scaleDown o u3.dest
  have u5 := Dispatch.mov64Imm64Step o u4.dest 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide)
    0x823ee08fb823ee09 b205633
  have u6 := recoverSlot o u5.dest
  have ax : reg (stage r (k+6)) 0 = num slot.val := by
    have m := u6.val
    unfold R at m
    erw [u5.val,u5.other 1 (by decide),u4.val] at m
    unfold R at m
    erw [u3.val] at m
    unfold R at m di
    erw [u2.val,u2.other 0 (by decide),u1.val,u1.other 7 (by decide),di] at m
    exact m.trans (mulIndex slot)
  have u7 := mov32RRStep o u6.dest 0xc1 rfl b205641
  have ix : reg (stage r (k+7)) 1 = num slot.val := u7.val.trans (by
    change ((reg (stage r (k+6)) 0).setWidth 32).setWidth 64 = _
    rw [ax]
    exact Sched.idxExt slot)
  have st7 := ((((((u1.still.trans u2.still).trans u3.still).trans u4.still).trans u5.still).trans u6.still).trans u7.still)
  have bn := slotEntryNat slot
  have rd : Backed (M r (k+7)) ((reg (stage r (k+7)) 1 <<< 3) + 0x20d120) 8 := by
    rw [ix]; change Backed _ (slotEntry slot) _
    exact (live.flow (P := fun _ => False) (.plain st7)).backed (by omega) (by omega)
  have u8 := Transfer.op59d6 o u7.dest b205643 rd
  have base : reg (stage r (k+8)) 2 = c6iMetalLayout.slotPml4 slot := by
    rw [u8.val,ix]
    exact (stillMemLoadEq st7 (slotEntry slot) 64 (by omega)).trans entry
  have u9 := Transfer.op59de o u8.dest b20564b
  have u10 := Transfer.op59e5 o u9.dest b205652
  obtain ⟨u11,_⟩ := Transfer.op59e8 o u10.dest b205655
  have u12 := Transfer.op59ec o u11.dest b205659
  have u13 := Transfer.op59f6 o u12.dest b205663
  obtain ⟨u14,f⟩ := Transfer.op59f9 o u13.dest b205666
  have low : cc (stage r (k+14)) 4 = true := by
    rw [f,u13.other 8 (by decide),u12.other 8 (by decide),u11.val,u10.val,u9.val,base,
      show (c6iMetalLayout.slotPml4 slot + 0x3000) >>> 32 = 0 from Transfer.ptLow slot]
    rfl
  have u15 := Transfer.op59fc o u14.dest b205669
  have u16 := xor32SelfStep o u15.dest 0xd2 rfl rfl b20566d
  have u17 := unmapNop o u16.dest
  refine ⟨u17.dest,st7.trans (((((((((u8.still.trans u9.still).trans u10.still).trans u11.still).trans u12.still).trans u13.still).trans u14.still).trans u15.still).trans u16.still).trans u17.still),?_,?_,(u17.regs 2).trans u16.val,?_⟩
  · unfold R
    rw [u17.regs 0, u16.other 0 (by decide), u15.other 0 (by decide), u14.regs 0, u13.other 0 (by decide), u12.other 0 (by decide), u11.other 0 (by decide), u10.other 0 (by decide), u9.other 0 (by decide), u8.other 0 (by decide), u7.other 0 (by decide),ax]
  · unfold R
    rw [u17.regs,u16.other 1 (by decide),u15.val,low,u14.regs 6, u13.other 6 (by decide), u12.other 6 (by decide), u11.other 6 (by decide), u10.other 6 (by decide),u9.val,base]
    rfl
  · intro z n0 n1 n2 n6 n8
    unfold R
    rw [u17.regs z, u16.other z n2, u15.other z n1, u14.regs z, u13.other z n1, u12.other z n1, u11.other z n8, u10.other z n8, u9.other z n6, u8.other z n2, u7.other z n1, u6.other z n0, u5.other z n0, u4.other z n1, u3.other z n1, u2.other z n1, u1.other z n0]

structure ProcFlow (r : KernelRun) (k l : Nat) (P : Word → Prop) : Prop where
  order : k ≤ l
  quiet : ∀ j, k ≤ j → j < l → NoIssue r j
  controls : Sched.KeptControls (stage r k) (stage r l)
  tick : ∀ j, k ≤ j → j < l → ∀ x : Word, x.toNat < 0x1200000 → ¬ P x →
    (M r (j+1))[x]? = (M r j)[x]?
  frame : ∀ x, Protected x → ¬ P x → (M r l)[x]? = (M r k)[x]?
  live : ∀ x, Protected x → ((M r k)[x]?).isSome → ((M r l)[x]?).isSome

variable {Q : Word → Prop} {u : Nat}

theorem ProcFlow.ofFlow (f : Flow r k l P) : ProcFlow r k l P :=
  ⟨f.order,f.quiet,.ofFixed f.fixed,f.tick,f.frame,f.live⟩

theorem ProcFlow.ofTrail (f : Sched.Trail r k l Sched.noWrite) : ProcFlow r k l P :=
  ⟨f.order,f.quiet,f.ctrl,fun j lo hi x low _ => f.tick j lo hi x low id,
    fun x hx _ => f.frame x hx id,fun x hx live => by rw [f.frame x hx id]; exact live⟩

theorem ProcFlow.allow (f : ProcFlow r k l P) (sub : ∀ x, P x → Q x) : ProcFlow r k l Q :=
  ⟨f.order,f.quiet,f.controls,fun j lo hi x low ne => f.tick j lo hi x low (ne ∘ sub x),
    fun x hx ne => f.frame x hx (ne ∘ sub x),f.live⟩

theorem ProcFlow.trans (f : ProcFlow r k l P) (g : ProcFlow r l u P) : ProcFlow r k u P := by
  refine ⟨Nat.le_trans f.order g.order,?_,f.controls.trans g.controls,?_,
    fun x hx ne => (g.frame x hx ne).trans (f.frame x hx ne),
    fun x hx v => g.live x hx (f.live x hx v)⟩
  · intro j lo hi
    by_cases h : j < l
    · exact f.quiet j lo h
    · exact g.quiet j (by omega) hi
  · intro j lo hi
    by_cases h : j < l
    · exact f.tick j lo h
    · exact g.tick j (by omega) hi

theorem ProcFlow.join (f : ProcFlow r k l P) (g : ProcFlow r l u Q) :
    ProcFlow r k u (fun x => P x ∨ Q x) :=
  (f.allow fun _ => Or.inl).trans (g.allow fun _ => Or.inr)

theorem ProcFlow.read (f : ProcFlow r k l P) (a : Word) (n : Nat)
    (hi : a.toNat + n/8 ≤ 0x1600000) (off : ∀ i < n/8, ¬ P (a + BitVec.ofNat 64 i)) :
    D r l a n = D r k a n := by
  apply memLoad_eq_of_bytes
  intro i h
  exact f.frame _ (.inl (by rw [small_add (by omega)]; omega)) (off i h)

theorem ProcFlow.tables (f : ProcFlow r k l P) (v : LiveTables (M r k)) : LiveTables (M r l) :=
  fun x lo hi => f.live x (.inl (by omega)) (v x lo hi)

theorem ProcFlow.space (f : ProcFlow r k l P) (h : Space (M r k) sp n) : Space (M r l) sp n :=
  h.move (fun _ c => ⟨c.lo,c.hi,fun i hi =>
    f.live _ (.inl (by have := c.hi; rw [small_add (by omega)]; omega)) (c.live i hi)⟩)

theorem ProcFlow.bank (f : ProcFlow r k l P) (b : Sched.Bank r k)
    (off : ∀ x, P x → ¬ remoteByte x) : Sched.Bank r l :=
  b.move (fun x h => f.live x (.inl h)) (fun x h => f.frame x (.inr h) (fun hx => off x hx h))

theorem ProcFlow.saved {ws : List Word} (f : ProcFlow r k l P) (h : Words (M r k) sp ws)
    (off : ∀ x : Word, sp.toNat ≤ x.toNat → x.toNat < 0x1600000 → ¬ P x) :
    Words (M r l) sp ws := h.above fun x ge hi => f.frame x (.inl hi) (off x ge hi)

def MappedCount (slot : Slot) := Sched.field slot 0x2f8
def UserRoot (slot : Slot) := Sched.field slot 0x2d8
def UnmapWrites (sp : Word) (slot : Slot) (x : Word) :=
  StackPart sp x ∨ UserLeaves slot x ∨ RangeMask (MappedCount slot) 8 x

theorem unmapAway {x : Word} (low : x.toNat < 0x1200000)
    (off : ¬ RangeMask (MappedCount slot) 8 x) : ¬ UnmapWrites sp slot x := by
  have := unmapPtNat slot
  unfold UnmapWrites StackPart UserLeaves RangeMask
  unfold RangeMask at off
  omega

theorem unmapOffSpine (hi : sp.toNat + 8 ≤ 0x1600000) (x : Word)
    (w : UnmapWrites sp slot x) : ¬ Spine slot x := by
  intro e
  have lo := Nat.le_trans (show 0x1a00000 ≤ c6iMetalLayout.pageTables.base.toNat by decide) e.1.1
  have off := Sched.fieldNat slot (j := 0x2f8) (by decide)
  rcases w with stk | leaf | cnt
  · have := stk.2; omega
  · exact e.2 leaf
  · unfold RangeMask MappedCount at cnt; omega

private theorem saveMapCount (o : Ordinary r) (h : Reached r k root 0x205684)
    (di : R r k 7 = Sched.proc slot) (live : LiveTables (M r k)) :
    Reached r (k+1) root 0x20568f ∧ (∀ z, R r (k+1) z = R r k z) ∧
    Flow r k (k+1) (RangeMask (MappedCount slot) 8) ∧ D r (k+1) (MappedCount slot) 64 = 0 := by
  have nat : (MappedCount slot).toNat = 0x20d210 + 912*slot.val + 0x2f8 :=
    Sched.fieldNat slot (by decide)
  have e : (AddrMode.base 7 (.d32 0x2f8)).addr (stage r k) 0x20568f = MappedCount slot := by
    change R r k 7 + 0x2f8 = _
    rw [di]
    exact (by decide : ∀ s, Sched.proc s + 0x2f8 = MappedCount s) slot
  obtain ⟨dest,regs,fl,after⟩ := store64Imm32Step (P := RangeMask (MappedCount slot) 8) o h
    0x48 (by decide) (.base 7 (.d32 0x2f8)) (by decide) rfl rfl 0 b205684 e
    (live.writable (by omega) (by omega)) (by omega) (by
      intro j hj; unfold RangeMask; rw [small_add (by omega)]; omega)
  exact ⟨dest,regs,fl,memLoad_after_store_self after (by omega) (by decide) (by decide)⟩

private structure Emptied (r : KernelRun) (k l : Nat) (root sp ret : Word) (slot : Slot) : Prop where
  dest : Reached r l root 0x20568f
  bank : UnmapBank r l slot
  flow : Flow r k l (UnmapWrites sp slot)
  leaves : ClearedLeaves (M r l) slot 32768
  count : D r l (MappedCount slot) 64 = 0
  saved : Words (M r l) (sp-8) [R r k 5,ret]
  ptr : R r l 4 = sp - 8
  di : R r l 7 = Sched.proc slot
  ax : R r l 0 = num slot.val
  keep : ∀ z, callee z → z ≠ 4 → z ≠ 5 → R r l z = R r k z

private theorem fullClear (o : Ordinary r) (h : Reached r k root 0x205670)
    (b : UnmapBank r k slot) (rt : Sched.IsRoot root)
    (cx : R r k 1 = ptBase slot) (dx : R r k 2 = 0) :
    ∃ l, Reached r l root 0x205684 ∧ (∀ z, z ≠ 2 → R r l z = R r k z) ∧
      Flow r k l (UserLeaves slot) ∧ ClearedLeaves (M r l) slot 32768 := by
  obtain ⟨hl,_,regs,fl,clear⟩ := clearLeafLoop o h b rt cx dx 32768 (by decide)
  exact ⟨_,hl,regs,fl,clear⟩

private theorem unmapClear (o : Ordinary r) (h : Reached r k root 0x205620)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret)
    (room : Space (M r k) sp 1) (di : R r k 7 = Sched.proc slot)
    (b : UnmapBank r k slot) (rt : Sched.IsRoot root) (live : LiveTables (M r k))
    (entry : D r k (slotEntry slot) 64 = c6iMetalLayout.slotPml4 slot) :
    ∃ l, Emptied r k l root sp ret slot := by
  have stk : Stack r k 1 [ret] := Stack.start (by unfold R at ptr; rw [ptr]; exact room)
    (by unfold R at ptr; rw [ptr]; exact top)
  have p0 := push o h rfl stk.free.fst 0x55 (by unfold PushOpcode; decide) b205620
  have p1 := mov64RRStep o p0.dest 0x48 0xe5 (by decide) rfl b205621
  have f2 : Flow r k (k+2) (StackPart sp) :=
    (pushFlow p0 (by unfold R at ptr; rw [ptr]; exact Nat.le_refl _)).trans (.plain p1.still)
  have words := ((stk.push p0).still p1.still (p1.other 4 (by decide))).words
  have pos : reg (stage r (k+2)) 4 = sp-8 := (p1.other 4 (by decide)).trans
    (p0.ptr.trans (congrArg (·-8) ptr))
  erw [pos] at words
  have bn := slotEntryNat slot
  have ent := (flowMemLoadEq f2 (slotEntry slot) 64 (by omega) (by
    intro i hi; unfold StackPart; rw [small_add (by omega)]; omega)).trans entry
  obtain ⟨dest,st,ax,cx,dx,keep⟩ := unmapIndex o p1.dest
    ((p1.other 7 (by decide)).trans ((p0.regs 7 (by decide)).trans di)) (live.flow f2) ent
  have f19 := f2.trans (.plain st)
  have b19 := b.flow f19 (fun x w => unmapOffSpine (slot := slot) top.hi x (.inl w))
  obtain ⟨l,hl,regs,fl,cleared⟩ := fullClear o dest b19 rt cx dx
  have keep19 : ∀ z, z ≠ 0 → z ≠ 1 → z ≠ 2 → z ≠ 6 → z ≠ 8 → z ≠ 5 →
      R r l z = R r (k+1) z := fun z n0 n1 n2 n6 n8 n5 =>
    (regs z n2).trans ((keep z n0 n1 n2 n6 n8).trans (p1.other z n5))
  have arg := (keep19 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    ((p0.regs 7 (by decide)).trans di)
  obtain ⟨endpc,last,fs,zero⟩ := saveMapCount o hl arg ((live.flow f19).flow fl)
  have all : Flow r k _ (UnmapWrites sp slot) :=
    (f19.join (fl.join fs))
  have n := Sched.fieldNat slot (j := 0x2f8) (by decide)
  have bp := unmapPtNat slot
  refine ⟨_,endpc,b.flow all (unmapOffSpine top.hi),all,keepLeaves fs ?_ cleared,zero,
    words.above ?_,?_,(last 7).trans arg,(last 0).trans ((regs 0 (by decide)).trans ax),?_⟩
  · intro x hx
    unfold MappedCount RangeMask at hx
    unfold UserLeaves RangeMask
    omega
  · intro x ge hi
    have := words.first.lo
    refine ((fl.join fs).frame x (.inl hi) ?_).trans (st.frame x hi)
    unfold UserLeaves RangeMask MappedCount; omega
  · exact (last 4).trans ((regs 4 (by decide)).trans
      ((keep 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans pos))
  · intro z hc z4 z5
    refine (last z).trans ((keep19 z ?_ ?_ ?_ ?_ ?_ z5).trans (p0.regs z z4))
    all_goals rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def unmapRoot (m : Ram) (root : Word) (slot : Slot) :=
  if memLoad m 0x20d1f0 32 = BitVec.ofNat 32 slot.val then c6iMetalLayout.slotPml4 slot else root

structure ProcBack (r : KernelRun) (k l : Nat) (root ret sp : Word) (P : Word → Prop) : Prop where
  dest : Reached r l root ret
  rsp : R r l 4 = sp+8
  callee : ∀ z, callee z → z ≠ 4 → R r l z = R r k z
  flow : ProcFlow r k l P

structure Unmapped (r : KernelRun) (k l : Nat) (root ret sp : Word) (slot : Slot) : Prop where
  back : ProcBack r k l (unmapRoot (M r k) root slot) ret sp (UnmapWrites sp slot)
  bank : Sched.Bank r l
  clear : ClearedLeaves (M r l) slot 32768
  count : D r l (MappedCount slot) 64 = 0

private theorem Emptied.finish (e : Emptied r k l root sp ret slot)
    (dest : Reached r u (unmapRoot (M r k) root slot) ret)
    (ptr : R r u 4 = sp+8) (bp : R r u 5 = R r k 5)
    (keep : ∀ z, callee z → z ≠ 4 → z ≠ 5 → R r u z = R r l z)
    (f : ProcFlow r l u (fun _ => False)) : Unmapped r k u root ret sp slot := by
  refine ⟨⟨dest,ptr,?_,(ProcFlow.ofFlow e.flow).trans (f.allow (fun _ => False.elim))⟩,
    f.bank e.bank.bank (fun _ => False.elim),?_,?_⟩
  · intro z hc z4
    by_cases h : z = 5
    · subst z; exact bp
    exact (keep z hc z4 h).trans (e.keep z hc z4 h)
  · intro j hj
    refine Eq.trans ?_ (e.leaves j hj)
    apply memLoad_eq_of_bytes
    intro a ha
    refine f.frame _ (.inr (.inl ?_)) id
    have := leafNat slot hj
    have := unmapPtNat slot
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · have pos := Sched.fieldNat slot (j := 0x2f8) (by decide)
    exact (f.read _ _ (by unfold MappedCount; omega) (fun _ _ => id)).trans e.count

theorem user_unmap_all (o : Ordinary r) (hw : Sched.Hardware r) (h : Reached r k root 0x205620)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Space (M r k) sp 1)
    (low : ret.toNat < 2^32) (di : R r k 7 = Sched.proc slot)
    (b : UnmapBank r k slot) (rt : Sched.IsRoot root) (live : LiveTables (M r k))
    (entry : D r k (slotEntry slot) 64 = c6iMetalLayout.slotPml4 slot)
    (cr3 : D r k (UserRoot slot) 64 = c6iMetalLayout.slotPml4 slot) :
    ∃ l, Unmapped r k l root ret sp slot := by
  obtain ⟨l,e⟩ := unmapClear o h ptr top room di b rt live entry
  have lv := live.flow e.flow
  have cnt : (MappedCount slot).toNat = 0x20d210 + 912*slot.val + 0x2f8 :=
    Sched.fieldNat slot (by decide)
  have ub : (UserRoot slot).toNat = 0x20d210 + 912*slot.val + 0x2d8 :=
    Sched.fieldNat slot (by decide)
  have curEq : D r l 0x20d1f0 32 = D r k 0x20d1f0 32 := by
    apply flowMemLoadEq e.flow _ _ (by decide)
    intro j hj
    have a : ((0x20d1f0 : Word) + BitVec.ofNat 64 j).toNat = 0x20d1f0 + j :=
      small_add (a := 0x20d1f0) (i := j) (by change 0x20d1f0 + j < _; omega)
    exact unmapAway (by omega) (by unfold RangeMask; omega)
  obtain ⟨cmp,f⟩ := cmpMR32 o e.dest 0 (.rip 0x7b5b) (by decide) rfl rfl b20568f
    (a := 0x20d1f0) rfl (lv.backed (by decide) (by decide))
  have cond : cc (stage r (l+1)) 5 = decide (D r k 0x20d1f0 32 ≠ BitVec.ofNat 32 slot.val) := by
    rw [cc,f,cmpNe]
    change decide ((D r l 0x20d1f0 32).toNat ≠ ((R r l 0).setWidth 32).toNat) = _
    rw [curEq,e.ax,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    change (D r k 0x20d1f0 32).toNat ≠ ((Sched.idx slot).setWidth 32).toNat ↔ _
    rw [Sched.keyLow]; simp only [Ne,BitVec.toNat_inj]; rfl
  have br := cond8 o cmp.dest 5 0xd _ cond b205695 (by decide)
  have s2 := cmp.still.trans br.still
  have d2 := br.dest
  have pos := (br.regs 4).trans ((cmp.regs 4).trans e.ptr)
  have saved := e.saved.above (mem' := M r (l+2)) (.plain s2.frame)
  have current : unmapRoot (M r k) root slot =
      if D r k 0x20d1f0 32 = BitVec.ofNat 32 slot.val then c6iMetalLayout.slotPml4 slot else root := rfl
  by_cases eq : D r k 0x20d1f0 32 = BitVec.ofNat 32 slot.val
  case neg =>
    rw [decide_eq_true eq] at d2
    have pop2 := pop o d2 pos saved.first 0x5d (by unfold PopOpcode; decide) (by decide) b2056a4
    have leave3 := leave o pop2.dest pop2.ptr (saved.rest.first.move pop2.below) low b2056a5
    refine ⟨_, e.finish (by rw [current,ite_eq_right eq]; exact leave3.dest)
      (leave3.val.trans (by rw [BitVec.sub_add_cancel]))
      ((leave3.other 5 (by decide)).trans pop2.val) ?_
      (.ofFlow (.plain ((s2.trans pop2.still).trans leave3.still)))⟩
    exact fun z _ n4 n5 => (leave3.other z n4).trans ((pop2.regs z n5 n4).trans ((br.regs z).trans (cmp.regs z)))
  rw [decide_eq_false (fun ne => ne eq)] at d2
  have addr : (AddrMode.base 7 (.d32 0x2d8)).addr (stage r (l+2)) 0x20569e = UserRoot slot := by
    change reg (stage r (l+2)) 7 + 0x2d8 = _
    rw [br.regs,cmp.regs]
    change R r l 7 + 0x2d8 = _
    rw [e.di]
    exact (by decide : ∀ i, Sched.proc i + 0x2d8 = UserRoot i) slot
  have mv := Dispatch.load64Step o d2 0x48 (by decide) 7 (.base 7 (.d32 0x2d8))
    (by decide) rfl rfl b205697 addr
    ((lv.flow (P := fun _ => False) (.plain s2)).backed (by omega) (by omega))
  have arg : reg (stage r (l+3)) 7 = c6iMetalLayout.slotPml4 slot := mv.val.trans
    ((flowMemLoadEq (e.flow.trans (.plain s2)) _ 64 (by omega) (by
      intro j hj
      have := small_add (a := UserRoot slot) (i := j) (by omega)
      exact unmapAway (by omega) (by unfold RangeMask; omega))).trans cr3)
  have pop3 := pop o mv.dest ((mv.other 4 (by decide)).trans pos) (saved.first.move mv.below)
    0x5d (by unfold PopOpcode; decide) (by decide) b20569e
  have jump := jump32 o pop3.dest 0x1e48 b20569f (by decide)
  have st := ((s2.trans mv.still).trans pop3.still).trans jump.still
  have here : Sched.Here r (l+5) root 0x2074ec :=
    ⟨jump.dest,e.bank.bank.same st.frame st.high.ram⟩
  have result := arch_write_cr3 o here (hw.control here)
    ((jump.regs 7).trans ((pop3.regs 7 (by decide) (by decide)).trans arg)) (.inr ⟨slot,rfl⟩)
    ((jump.regs 4).trans pop3.ptr)
    (((saved.rest.first.move mv.below).move pop3.below).move jump.below) low
  refine ⟨_,e.finish (by rw [current,ite_eq_left eq]; exact result.atEnd.dest)
    (result.ptr.trans (by rw [BitVec.sub_add_cancel]))
    ((result.regs 5 (by decide)).trans ((jump.regs 5).trans pop3.val)) ?_
    ((ProcFlow.ofFlow (.plain st)).trans (.ofTrail result.trail))⟩
  intro z hc n4 n5
  have n7 : z ≠ 7 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact (result.regs z n4).trans ((jump.regs z).trans ((pop3.regs z n5 n4).trans
    ((mv.other z n7).trans ((br.regs z).trans (cmp.regs z)))))

theorem Unmapped.procField {s : Slot} {off bits : Nat}
    (u : Unmapped r k l root ret sp slot) (size : off + bits/8 ≤ 912)
    (apart : s ≠ slot ∨ off + bits/8 ≤ 760 ∨ 768 ≤ off) :
    D r l (Sched.field s off) bits = D r k (Sched.field s off) bits := by
  have := Sched.fieldNat s (j := off) (by omega)
  have count : (MappedCount slot).toNat = 0x20d210 + 912*slot.val + 760 :=
    Sched.fieldNat slot (by decide)
  apply u.back.flow.read _ _ (by omega)
  intro i lt
  have := small_add (a := Sched.field s off) (i := i) (by omega)
  apply unmapAway (by omega)
  unfold RangeMask
  by_cases eq : s.val = slot.val
  · have same := apart.resolve_left (fun ne => ne (Fin.ext eq))
    omega
  omega

theorem ProcFlow.keepLeaves (fl : ProcFlow r k l P) (off : ∀ x, P x → ¬ UserLeaves slot x)
    (clear : ClearedLeaves (M r k) slot 32768) : ClearedLeaves (M r l) slot 32768 := by
  intro j hj
  refine Eq.trans ?_ (clear j hj)
  apply memLoad_eq_of_bytes
  intro i hi
  have := leafNat slot hj
  have := unmapPtNat slot
  have inside : UserLeaves slot (Leaf slot j + BitVec.ofNat 64 i) := by
    apply leafRange hj
    unfold RangeMask
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  exact fl.frame _ (leavesProtected inside) (fun hit => off _ hit inside)

end Channel
end JobChannel.HTTPS.Agent.Low
