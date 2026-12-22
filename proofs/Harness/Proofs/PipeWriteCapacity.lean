import Harness.Proofs.PipeReadLength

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

open Pipes Loop
variable {u l : Nat} {w : Word} {mem mem' : Ram}
variable {d : Harness.Pipe} {wr : Bool} {entry depth : Nat} {ret : Word}
variable {addr asked : Word}

theorem ringMaxCode : Slice 0x2027bd [0xb8,0x00,0x10,0x00,0x00] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem ringMax (o : Ordinary r) (h : Reached r k root 0x2027bd) :
    Changed r k root 0x2027c2 0 0x00001000 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2027c2
    (mov_r32_imm32_effect_step 0x2027bd 0xb8 (by unfold MovImmOpcode; decide) 0x00001000)
    (mov_r32_imm32_effect_exact 0x2027bd 0xb8 (by unfold MovImmOpcode; decide) 0x00001000)
    h.pc ringMaxCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem subUsed (o : Ordinary r) (h : Reached r k root 0x2027c2)
    (area : Area (r.state k).cpu.external d) (bound : used r k d ≤ 4096)
    (offset : reg (stage r k) 14 = stride d) (cap : reg (stage r k) 0 = 4096) :
    Changed r k root 0x2027c9 0 (num (4096 - used r k d)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have addr : reg (stage r k) 14 + 0x212970 = base d + 16 := by rw [offset,countAt]
  have rd := area.stage.count.toBacked
  have count : (memLoad (stage r k).external (base d+16) 32).toNat = used r k d := wordAt rd
  rw [←addr] at rd count
  obtain ⟨t,step,e⟩ := plain h 0x2027c9
    (sub_r32_m32_rex_effect_step_data 0x2027c2 0x41 (by decide) 0
      (.base 14 (.d32 0x212970)) (by decide) rfl rfl)
    (sub_r32_m32_rex_effect_exact_data 0x2027c2 0x41 (by decide) 0
      (.base 14 (.d32 0x212970)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ (by constructor; decide; decide; kernel_rfl) rfl rfl
  have v : reg t 0 = (lo (stage r k) 0 - memLoad (stage r k).external
      (reg (stage r k) 14 + 0x212970) 32).setWidth 64 := e.writes
  refine Fetched.change step o (v.trans ?_) ?_
  · rw [lo,cap]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_sub,count,num_small (by omega)]
    change (2^32 - used r k d + 4096) % 2^32 % 2^64 = _
    omega
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem belowOrEqual (x y : Word) :
    condHolds 6 (cmpSpec x y) = decide (x.toNat ≤ y.toNat) := by
  rw [condHolds_6,cmpSpec_ZF,Refine.cmpSpec_CF,Bool.eq_iff_iff]
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨fun z => z.elim Nat.le_of_lt (fun e => e ▸ Nat.le_refl _),
    fun z => (Nat.lt_or_eq_of_le z).imp_right BitVec.eq_of_toNat_eq⟩

theorem Body.capacity (s : Body r k l root 0x2027bd ret d true addr asked 14 (stride d))
    (o : Ordinary r) (space : Area (r.state k).cpu.external d)
    (bound : used r k d ≤ 4096) :
    Body r k (l+4) root (if used r k d + amount asked ≤ 4096 then 0x202856 else 0x2027d2)
      ret d true addr asked 14 (stride d) := by
  have a := ringMax o s.dest
  have step := s.over.trans (.plain a.still)
  have us : used r (l+1) d = used r k d := step.frame.used d
  have b := subUsed o a.dest (step.frame.area space) (us ▸ bound)
    ((a.other 14 (by decide)).trans s.ref) a.val
  obtain ⟨c,cmp⟩ := Loop.compare o b.dest 0xc3 rfl (by constructor; decide; decide; kernel_rfl)
  change flags (stage r (l+3)) = cmpSpec (reg (stage r (l+2)) 3) (reg (stage r (l+2)) 0) at cmp
  have cond : cc (stage r (l+3)) 6 = decide (used r k d + amount asked ≤ 4096) := by
    have cap := amount_bound asked
    rw [cc,cmp,belowOrEqual,b.val,us,b.other 3 (by decide),a.other 3 (by decide),s.cap,
      num_small (i := amount asked) (by omega),
      num_small (i := 4096-used r k d) (by omega),Bool.eq_iff_iff,
      decide_eq_true_eq,decide_eq_true_eq]
    omega
  have e := cond32 o c.dest 6 0x84 _ cond (by constructor; decide; decide; kernel_rfl) (by decide)
  have dest := e.dest
  simp only [decide_eq_true_eq] at dest
  have keep (j : BitVec 5) (n0 : j ≠ 0) : reg (stage r (l+4)) j = reg (stage r l) j :=
    (e.regs j).trans ((c.regs j).trans ((b.other j n0).trans (a.other j n0)))
  exact ⟨s.toPath.step ((a.still.trans b.still).trans (c.still.trans e.still))
    dest (keep 4 (by decide)) (fun _ j hj => keep j (upper_regs j hj).1),
    (keep 7 (by decide)).trans s.proc,(keep 2 (by decide)).trans s.address,
    (keep 1 (by decide)).trans s.count,(keep 3 (by decide)).trans s.cap,
    (keep 14 (by decide)).trans s.ref⟩

end JobChannel.HTTPS.Agent.Low
