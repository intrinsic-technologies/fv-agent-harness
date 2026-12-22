import Harness.Proofs.VmHugeScanProbe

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

open Kernel.Spec.PageTable

variable {j c : Nat}

theorem op20b9fc (o : Ordinary r) (h : Here r k root 0x20b9fc) :
    Put r k root 0x20ba02 14 0 ∧ flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h.dest 0x20ba02
    (mov_r32_imm32_rex_effect_step 0x20b9fc 0x41 0xbe (by decide) (by unfold MovImmOpcode; decide) 0)
    (mov_r32_imm32_rex_effect_exact 0x20b9fc 0x41 0xbe (by decide) (by unfold MovImmOpcode; decide) 0)
    h.dest.pc bytes20b9fc rfl rfl
  refine ⟨put h.bank (Fetched.change step o e.writes ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by change _ ∉ [Component.reg 14,.rip]; decide) rfl

theorem op20ba15 (o : Ordinary r) (h : Here r k root 0x20ba15) :
    Put r k root 0x20ba18 3 (R r k 0) ∧ flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h.dest 0x20ba18
    (mov_r64_r64_effect_step 0x20ba15 0x48 0xc3 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x20ba15 0x48 0xc3 (by decide) rfl)
    h.dest.pc bytes20ba15 rfl rfl
  refine ⟨put h.bank (Fetched.change step o e.writes ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by change _ ∉ [Component.reg 3,.rip]; decide) rfl

theorem hugeScanCheck (o : Ordinary r) (h : Here r l root 0x20b9f0)
    (s : HugeScanRegs r k l slot sp ret j n c)
    (ax : R r l 0 = hugeBit (M r k) slot (hugeVaAt j)) (lt : c < n) (hi : n ≤ Hybrid.hugePages slot) :
    let count := hugeNextCount (M r k) slot j c
    Walk r l (l+7) root (if count = n then 0x20ba1c else 0x20ba0b) noWrite ∧
      HugeScanRegs r k (l+7) slot sp ret j n count := by
  dsimp only
  have a : Put r l root 0x20b9f3 1 (R r l 14) :=
    put h.bank (Channel.mov64RRStep o h.dest 0x4c 0xf1 (by decide) rfl bytes20b9f0)
  have b : Put r (l+1) root 0x20b9fa 1 (R r (l+1) 1 + 0x200000) := put a.atEnd.bank
    (hugeAddImm o a.atEnd.dest 0x48 0xc1 0x200000 (by decide) rfl rfl bytes20b9f3)
  obtain ⟨test,hz⟩ := Channel.test32SelfStep o b.atEnd.dest 0xc0 rfl rfl bytes20b9fa
  have d : Keep r (l+2) root 0x20b9fc := keep b.atEnd.bank test
  obtain ⟨e,fl⟩ := op20b9fc o d.atEnd
  have f : Put r (l+4) root 0x20ba06 14 (if cc (stage r (l+4)) 4 then R r (l+4) 1 else R r (l+4) 14) :=
    put e.atEnd.bank (hugeCmov o e.atEnd.dest 4 0x4c 0xf1 (by decide) rfl bytes20ba02)
  have zero : cc (stage r (l+4)) 4 = decide (hugeFreeAt (M r k) slot j) := by
    change cc _ 4 = decide ((R r (l+2) 0).setWidth 32 = 0) at hz
    rw [cc,fl,←cc,hz,b.other 0 (by decide),a.other 0 (by decide),ax]; rfl
  have count : R r (l+5) 14 = num (0x200000 * hugeNextCount (M r k) slot j c) := by
    rw [f.val,zero,e.other 1 (by decide),d.regs,b.val,a.val,s.count,e.val,hugeNextCount]
    by_cases ok : hugeFreeAt (M r k) slot j
    · rw [decide_eq_true ok,ite_eq_left rfl,ite_eq_left ok]
      change num _ + num 0x200000 = _
      rw [Transfer.num_add]; exact congrArg num (by omega)
    · rw [decide_eq_false ok,ite_eq_right (by decide),ite_eq_right ok]; rfl
  obtain ⟨cmp,hf⟩ := Channel.cmp64RRStep o f.atEnd.dest 0x4d 0xee (by decide) rfl bytes20ba06
  have g : Keep r (l+5) root 0x20ba09 := keep f.atEnd.bank cmp
  have eq (x : BitVec 5) (ne : x ≠ 1) (ne' : x ≠ 14) : R r (l+5) x = R r l x := by
    rw [f.other x ne',e.other x ne',d.regs,b.other x ne,a.other x ne]
  have bound : hugeNextCount (M r k) slot j c ≤ n := by unfold hugeNextCount; split <;> omega
  have maxPages := Hybrid.hugePages_le slot
  have found : cc (stage r (l+6)) 4 = decide (hugeNextCount (M r k) slot j c = n) := by
    change flags _ = cmpSpec (R r (l+5) 14) (R r (l+5) 13) at hf
    rw [cc,hf,condHolds_4,cmpSpec_ZF,count,eq 13 (by decide) (by decide),s.size,Bool.eq_iff_iff,
      beq_iff_eq,decide_eq_true_eq,←BitVec.toNat_inj,Transfer.wordNat (by omega),Transfer.wordNat (by omega)]
    omega
  have t : Keep r (l+6) root (if hugeNextCount (M r k) slot j c = n then 0x20ba1c else 0x20ba0b) := by
    by_cases ok : hugeNextCount (M r k) slot j c = n
    · rw [ite_eq_left ok]
      exact keep g.atEnd.bank (cond8 o g.atEnd.dest 4 0x11 true (found.trans (decide_eq_true ok))
        bytes20ba09 (by decide))
    · rw [ite_eq_right ok]
      exact keep g.atEnd.bank (cond8 o g.atEnd.dest 4 0x11 false (found.trans (decide_eq_false ok))
        bytes20ba09 (by decide))
  have tr := (((((a.trail.trans b.trail).trans d.trail).trans e.trail).trans f.trail).trans g.trail).trans t.trail
  have same (x : BitVec 5) (ne : x ≠ 1) (ne' : x ≠ 14) : R r (l+7) x = R r l x := by
    rw [t.regs,g.regs,eq x ne ne']
  exact ⟨⟨t.atEnd,tr⟩,⟨s.frame.move tr (same 4 (by decide) (by decide)) (same 5 (by decide) (by decide)),
    (same 3 (by decide) (by decide)).trans s.bx,by rw [t.regs,g.regs,count],
    (same 13 (by decide) (by decide)).trans s.size,(same 15 (by decide) (by decide)).trans s.stop⟩⟩

theorem hugeScanAdvance (o : Ordinary r) (h : Here r l root 0x20ba0b)
    (s : HugeScanRegs r k l slot sp ret j n c) (hi : j < Hybrid.hugePages slot) :
    Walk r l (l+4) root (if j+1 < Hybrid.hugePages slot then 0x20b9e0 else 0x20ba1a) noWrite ∧
    HugeScanRegs r k (l+4) slot sp ret (j+1) n c := by
  have a : Put r l root 0x20ba12 0 (R r l 3 + 0x200000) := put h.bank
    (Channel.lea64Step o h.dest 0x48 (by decide) 0 (.base 3 (.d32 0x200000))
      (by decide) rfl rfl bytes20ba0b)
  obtain ⟨cmp,hf⟩ := Channel.cmp64RRStep o a.atEnd.dest 0x4c 0xfb (by decide) rfl bytes20ba12
  have b : Keep r (l+1) root 0x20ba15 := keep a.atEnd.bank cmp
  obtain ⟨d,fl⟩ := op20ba15 o b.atEnd
  have bound := Hybrid.hugePages_le slot
  have go : cc (stage r (l+3)) 2 = decide (j+1 < Hybrid.hugePages slot) := by
    change flags _ = cmpSpec (R r (l+1) 3) (R r (l+1) 15) at hf
    rw [cc,fl,hf,condHolds_2,Refine.cmpSpec_CF,a.other 3 (by decide),s.bx,a.other 15 (by decide),s.stop,
      Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    exact hugeVaOrder (by omega) bound
  have t : Keep r (l+3) root (if j+1 < Hybrid.hugePages slot then 0x20b9e0 else 0x20ba1a) := by
    by_cases ok : j+1 < Hybrid.hugePages slot
    · rw [ite_eq_left ok]
      exact keep d.atEnd.bank (cond8 o d.atEnd.dest 2 0xc6 true (go.trans (decide_eq_true ok)) bytes20ba18 (by decide))
    · rw [ite_eq_right ok]
      exact keep d.atEnd.bank (cond8 o d.atEnd.dest 2 0xc6 false (go.trans (decide_eq_false ok)) bytes20ba18 (by decide))
  have tr := ((a.trail.trans b.trail).trans d.trail).trans t.trail
  have same (x : BitVec 5) (ne : x ≠ 3) (ne' : x ≠ 0) : R r (l+4) x = R r l x := by
    rw [t.regs,d.other x ne,b.regs,a.other x ne']
  refine ⟨⟨t.atEnd,tr⟩,s.frame.move tr (same 4 (by decide) (by decide)) (same 5 (by decide) (by decide)),
    ?_,(same 14 (by decide) (by decide)).trans s.count,(same 13 (by decide) (by decide)).trans s.size,
    (same 15 (by decide) (by decide)).trans s.stop⟩
  rw [t.regs,d.val,b.regs,a.val,s.bx,hugeVaSucc]

end VmClock
end JobChannel.HTTPS.Agent.Low
