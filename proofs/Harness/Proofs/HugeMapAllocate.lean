import Harness.Proofs.HugeMapZero
import Harness.Proofs.HugeTable
import X86Proofs.Instructions.Or.Generated.Imm32.Triple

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
private theorem hugeMapNop (o : Ordinary r) (h : Here r k root 0x207a14) :
    Keep r k root 0x207a20 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := .sib 0 (some 0) 0 (.d32 0)
  let pre : List UInt8 := [0x66,0x66,0x66,0x2e]
  have hlen : nopMemLen pre am = 12 := by decide
  obtain ⟨t,step,e⟩ := plain h.dest 0x207a20
    (nop_m_effect_step 0x207a14 pre (by decide) (by decide) am (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x207a14 pre (by decide) (by decide) am (by decide) (by decide) (by decide))
    h.dest.pc (by rw [show encodeNopM pre am = [0x66,0x66,0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0] by decide]; exact bytes207a14) (by rw [hlen]; rfl) rfl
  exact keep h.bank (Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl))

theorem op207a40 (o : Ordinary r) (h : Here r k root 0x207a40) :
    Put r k root 0x207a47 12 (R r k 12 ||| 0xe7) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x207a47
    (or_r64_imm32_effect_step 0x207a40 0x49 0xcc 0xe7 (by decide) rfl rfl)
    (or_r64_imm32_effect_exact 0x207a40 0x49 0xcc 0xe7 (by decide) rfl rfl)
    h.dest.pc bytes207a40 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

structure HugeMapRegs (r : KernelRun) (k : Nat) (s : Fin 16) (i : Nat) (sp : Word) : Prop where
  ptr : R r k 4 = sp
  cx : R r k 1 = num s.val
  bx : R r k 3 = num i
  si : R r k 6 = hugeVaAt i + 0xfffffffe00000000
  di : R r k 7 = proc s
  r14 : R r k 14 = c6iMetalLayout.slotPml4 s + 0x23000

theorem hugeMapSetup (o : Ordinary r) (h : Here r k root 0x2079f7)
    (data : HugeMapData r k root slot i) (regs : HugeMapRegs r k slot i sp) :
    Walk r k (k+6) root 0x207a20 noWrite ∧ HugeZeroRegs r (k+6) slot i sp 0 := by
  have a : Put r k root 0x2079fa 15 (R r k 7) := put h.bank
    (Channel.mov64RRStep o h.dest 0x49 0xff (by decide) rfl bytes2079f7)
  have row := data.row.preserve (mem' := M r (k+1)) (fun x hx => a.trail.below x (by omega))
  have b : Put r (k+1) root 0x207a02 0 (c6iMetalLayout.slotBase slot) := by
    rw [←row.slotBase]
    exact put a.atEnd.bank (Dispatch.load64Step o a.atEnd.dest 0x48 (by decide) 0
      (.abs (some 1) 3 0x20d020) (by decide) rfl rfl bytes2079fa
      (by change (R r (k+1) 1 <<< 3) + 0x20d020 = _; rw [a.other 1 (by decide),regs.cx]) row.baseRead)
  have c : Put r (k+2) root 0x207a06 12 (R r (k+2) 0 + (R r (k+2) 6 <<< 0) + 0) := put b.atEnd.bank
    (Channel.lea64Step o b.atEnd.dest 0x4c (by decide) 4 (.sib 0 (some 6) 0 .none) (by decide)
      rfl rfl bytes207a02)
  have d : Put r (k+3) root 0x207a0d 12 (R r (k+3) 12 + 0x4000000) := put c.atEnd.bank
    (hugeAddImm o c.atEnd.dest 0x49 0xc4 0x4000000 (by decide) rfl rfl bytes207a06)
  have e : Put r (k+4) root 0x207a14 13 (hugeCursor 0) := put d.atEnd.bank
    (Trap.mov64Imm32Step o d.atEnd.dest 0x49 0xc5 (by decide) rfl rfl 0xfffff000 bytes207a0d)
  have f := hugeMapNop o e.atEnd
  have tr := ((a.trail.trans b.trail).trans c.trail).trans ((d.trail.trans e.trail).trans f.trail)
  have lt := Nat.le_trans (Nat.le_of_lt data.lt) (Hybrid.hugePages_le slot)
  refine ⟨⟨f.atEnd,tr⟩,?_,?_,?_,?_,?_,?_⟩
  · rw [f.regs,e.other 4 (by decide),d.other 4 (by decide),c.other 4 (by decide),
      b.other 4 (by decide),a.other 4 (by decide),regs.ptr]
  · rw [f.regs,e.other 3 (by decide),d.other 3 (by decide),c.other 3 (by decide),
      b.other 3 (by decide),a.other 3 (by decide),regs.bx]
  · rw [f.regs,e.other 14 (by decide),d.other 14 (by decide),c.other 14 (by decide),
      b.other 14 (by decide),a.other 14 (by decide),regs.r14]
  · rw [f.regs,e.other 15 (by decide),d.other 15 (by decide),c.other 15 (by decide),
      b.other 15 (by decide),a.val,regs.di]
  · rw [f.regs,e.other 12 (by decide),d.val,c.val,b.val,b.other 6 (by decide),a.other 6 (by decide),
      regs.si,BitVec.shiftLeft_zero,show ∀ x : Word, x + 0 = x from fun x => BitVec.add_zero x,
      hugePhysOffset slot lt]
  · rw [f.regs,e.val]

theorem hugeMapAllocate (o : Ordinary r) (h : Here r k root 0x2079f7) (room : Room sp 16)
    (data : HugeMapData r k root slot i) (regs : HugeMapRegs r k slot i sp) :
    ∃ l, Walk r k l root 0x207a56 (hugeMapMask slot i sp) ∧ R r l 4 = sp ∧
      HugeInstalled r l slot i (mappedCount r k slot) := by
  obtain ⟨setup,pre⟩ := hugeMapSetup o h data regs
  have d := (data.low setup.trail (fun _ z => False.elim z)).1
  obtain ⟨l,_,run,post,zero⟩ := hugeZero o setup.atEnd room d pre
  have a := op207a40 o run.atEnd
  have tr := setup.trail.before (run.trail.after a.trail)
  have hi := room.hi
  have lt := Nat.lt_of_lt_of_le data.lt (Hybrid.hugePages_le slot)
  have lo := (hugePhysBounds data.lt).2.2.1
  have tab : kernelPaths slot (M r (l+1)) := by
    intro b hb
    apply (data.paths b hb).of_agree
    intro x hx
    have sep : 0x1a00000 ≤ x.toNat ∧ x.toNat < 0x21a00000 := hx.1
    exact tr.byte x (.inr (.inl hx.1)) (by unfold localStack area; omega)
  have pde := hugePdeBounds slot lt
  have rd := (moveHugePde tr lt data.rd (by unfold localStack area; omega)).1
  have addr : R r (l+1) 14 + (R r (l+1) 3 <<< 3) + 0 = hugePde slot i := by
    rw [a.other 3 (by decide),a.other 14 (by decide),post.bx,post.r14]
    exact hugePdeIndex slot i
  have c := hugeMapCommit o a.atEnd data.base tab lt (a := hugePde slot i) rfl addr rd
    (by rw [a.other 15 (by decide),post.r15])
  have countAddr := fieldNat slot (j := 760) (by decide)
  have count : D r (l+1) (field slot 760) 64 = mappedCount r k slot :=
    tr.read _ _ (by omega) (by unfold area localStack; omega)
  refine ⟨_,⟨c.atEnd,(tr.widen ?_).trans (c.trail.widen ?_)⟩,?_,?_,c.pages.trans (congrArg (· + 512) count),
    ?_,c.paths⟩
  · rintro y (s|p)
    · exact .inl s
    · exact .inr (.inl p)
  · exact fun _ hit => .inr (.inr hit)
  · rw [c.regs,a.other 4 (by decide),post.ptr]
  · rw [c.entry,a.val,post.r12]
  · intro j hj
    obtain ⟨loc,far⟩ := hugePhysByte data.lt j hj
    rw [(a.trail.before c.trail).byte _ (.inr far) (by unfold pairMask area; omega)]
    exact zero j hj

end VmClock
end JobChannel.HTTPS.Agent.Low
