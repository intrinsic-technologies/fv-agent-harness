import Harness.Proofs.ImageLoop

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

structure HugeCopyRegs (r : KernelRun) (k : Nat) (sp bp : Word) (dst : Fin 16) (i : Nat)
    (source : Word) (j : Nat) : Prop where
  idx : reg (stage r k) 3 = num i
  ptr : reg (stage r k) 4 = sp
  frame : reg (stage r k) 5 = bp
  offset : reg (stage r k) 12 = num (4096*j)
  target : reg (stage r k) 13 = hugeFrame dst i
  entry : reg (stage r k) 14 = hugeFrame dst i
  base : reg (stage r k) 15 = source

theorem HugeCopyRegs.move (g : HugeCopyRegs r k sp b dst i a j)
    (eq : ∀ x, callee x → reg (stage r l) x = reg (stage r k) x) :
    HugeCopyRegs r l sp b dst i a j :=
  ⟨(eq 3 (by decide)).trans g.idx,(eq 4 (by decide)).trans g.ptr,(eq 5 (by decide)).trans g.frame,
   (eq 12 (by decide)).trans g.offset,(eq 13 (by decide)).trans g.target,
   (eq 14 (by decide)).trans g.entry,(eq 15 (by decide)).trans g.base⟩

theorem copyHugeCursor (o : Ordinary r) (h : Reached r k root 0x20bd5c) :
    Changed r k root 0x20bd5f 12 (reg (stage r k) 0) ∧ flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x20bd5f
    (mov_r64_r64_effect_step 0x20bd5c 0x49 0xc4 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x20bd5c 0x49 0xc4 (by decide) rfl)
    h.pc b20bd5c rfl rfl
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  · intro x ne
    exact e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by simp) rfl

theorem copyHugeNext (o : Ordinary r) (h : Reached r k root 0x20bd4d)
    (g : HugeCopyRegs r k sp b dst i a j) (lt : j < 512) :
    Reached r (k+4) root (if j+1 < 512 then 0x20bd40 else 0x20bd61) ∧
    Still r k (k+4) ∧ HugeCopyRegs r (k+4) sp b dst i a (j+1) := by
  have t : Changed r k root 0x20bd55 0 (reg (stage r k) 12 + 4096) :=
    lea64Step o h 0x49 (by decide) 0 (.sib 12 none 0 (.d32 4096)) (by decide) rfl rfl b20bd4d
  obtain ⟨u,f⟩ := cmp64Imm32Step o t.dest 0x49 0xfc 0x1ff000 (by decide) rfl rfl b20bd55
  obtain ⟨v,keep⟩ := copyHugeCursor o u.dest
  have fl : cc (stage r (k+3)) 2 = decide (j+1 < 512) := by
    change flags _ = cmpSpec (reg (stage r (k+1)) 12) (0x1ff000 : Word) at f
    rw [cc,keep,f,t.other 12 (by decide),g.offset,condHolds_2,Refine.cmpSpec_CF,
      Transfer.wordNat (by omega),Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    change 4096*j < 0x1ff000 ↔ _
    omega
  have br := cond8 o v.dest 2 0xdf _ fl b20bd5f (by decide)
  have done := br.dest
  simp only [decide_eq_true_eq] at done
  have next : reg (stage r (k+4)) 12 = num (4096*(j+1)) := by
    rw [br.regs,v.val,u.regs,t.val,g.offset]
    exact (Transfer.num_add (4096*j) 4096).trans (congrArg num (by omega))
  have eq (x : BitVec 5) (n0 : x ≠ 0) (n12 : x ≠ 12) : reg (stage r (k+4)) x = reg (stage r k) x := by
    rw [br.regs,v.other x n12,u.regs,t.other x n0]
  exact ⟨done,t.still.trans (u.still.trans (v.still.trans br.still)),
    (eq 3 (by decide) (by decide)).trans g.idx,(eq 4 (by decide) (by decide)).trans g.ptr,
    (eq 5 (by decide) (by decide)).trans g.frame,next,(eq 13 (by decide) (by decide)).trans g.target,
    (eq 14 (by decide) (by decide)).trans g.entry,(eq 15 (by decide) (by decide)).trans g.base⟩

theorem copyHugePage (o : Ordinary r) (h : Reached r k root 0x20bd40)
    (g : HugeCopyRegs r k sp b dst i a j) (lt : j < 512) (bound : sp.toNat ≤ 0x1600000)
    (room : Space (M r k) sp 2) (map : ForkMap r k root dst)
    (out : HighPage (M r k) (hugeFrame dst i + num (4096*j)))
    (inp : HighPage (M r k) (a + num (4096*j))) (hi : i < Hybrid.hugePages dst)
    (off : ∀ x, RangeMask (a + num (4096*j)) 4096 x → ¬ SliceBytes dst x) :
    ∃ l, Reached r l root 0x20bd4d ∧ HugeCopyRegs r l sp b dst i a j ∧
      Flow r k l (ByteWrites sp (hugeFrame dst i + num (4096*j)) 4096) ∧
      PageCopy (M r k) (M r l) (hugeFrame dst i + num (4096*j)) (a + num (4096*j)) := by
  have sep : ApartPages (hugeFrame dst i + num (4096*j)) (a + num (4096*j)) := by
    apply Classical.byContradiction; intro hn
    unfold ApartPages at hn
    rcases Nat.le_total (hugeFrame dst i + num (4096*j)).toNat (a + num (4096*j)).toNat with le | le
    · exact off _ ⟨Nat.le_refl _,by omega⟩ (hugePageContain dst hi lt ⟨le,by omega⟩)
    · exact off _ ⟨le,by omega⟩ (hugePageContain dst hi lt ⟨Nat.le_refl _,by omega⟩)
  have d : Changed r k root 0x20bd44 7 (reg (stage r k) 12 + (reg (stage r k) 13 <<< 0) + 0) :=
    lea64Step o h 0x4b (by decide) 7 (.sib 12 (some 13) 0 .none) (by decide) rfl rfl b20bd40
  have s : Changed r (k+1) root 0x20bd48 6
      (reg (stage r (k+1)) 15 + (reg (stage r (k+1)) 12 <<< 0) + 0) :=
    lea64Step o d.dest 0x4b (by decide) 6 (.sib 15 (some 12) 0 .none) (by decide) rfl rfl b20bd44
  have st := d.still.trans s.still
  have t := call o s.dest (by rw [s.other 4 (by decide),d.other 4 (by decide),g.ptr])
    ((Flow.plain (P := fun _ => False) st).cell room.fst) 0xffffb243 b20bd48 (by decide)
  have bd := sub8Bound room.fst
  have pre := (Flow.plain st).trans (Flow.push t bd)
  have zero : ∀ x : Word, x + 0 = x := fun x => BitVec.add_zero x
  obtain ⟨l,res,copied⟩ := kcopy_page o t.dest t.ptr
    ⟨t.keep ((Flow.plain (P := fun _ => False) st).cell room.fst),t.top⟩ (pre.cell room.rest.fst) (by decide)
    (map.flow pre (by intro x hx hit; have : 0x1a00000 ≤ x.toNat := hx.1.1; have := hit.2; omega))
    (out.flow pre) (inp.flow pre) sep
    (by rw [t.regs 7 (by decide),s.other 7 (by decide),d.val,g.offset,g.target,BitVec.shiftLeft_zero,
      zero,BitVec.add_comm])
    (by rw [t.regs 6 (by decide),s.val,d.other 15 (by decide),d.other 12 (by decide),g.base,g.offset,
      BitVec.shiftLeft_zero,zero])
  refine ⟨l,res.dest,g.move ?_,(pre.allow fun _ => Or.inl).trans (res.flow.allow ?_),?_⟩
  · intro x hx
    by_cases eq : x = 4
    · subst x; exact res.rsp.trans ((BitVec.sub_add_cancel sp 8).trans g.ptr.symm)
    have n6 : x ≠ 6 := by rintro rfl; exact (by decide : ¬callee 6) hx
    have n7 : x ≠ 7 := by rintro rfl; exact (by decide : ¬callee 7) hx
    rw [res.callee x hx eq,t.regs x eq,s.other x n6,d.other x n7]
  · rintro x (hs|hp)
    · exact .inl ⟨hs.1,by have := hs.2; omega⟩
    · exact .inr hp
  · intro t ht
    exact (copied t ht).trans (inp.keep pre (by
      intro x hx hs; have := inp.lo; have := hs.2; unfold RangeMask at *; omega) ht)

end Channel
end JobChannel.HTTPS.Agent.Low
