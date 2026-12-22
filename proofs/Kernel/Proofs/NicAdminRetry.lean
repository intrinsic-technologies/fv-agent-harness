import Kernel.Proofs.NicAdminBudget

namespace Kernel.Proofs.Direct.NicAdmin.Probe
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open NicExec (GuardCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure RetryLayout where
  header : Addr
  hit : Addr
  miss : Addr
  check : Addr
  exhausted : Addr
  stop : Addr
  tag : Fin 32
  counter : Fin 32
  mark : Fin 32
  status : Bool

def capLayout : RetryLayout :=
  ⟨0x208d10,0x208d42,0x208d1e,0x208d39,0x208d3d,0x208ed0,15,12,1,false⟩

def stsLayout : RetryLayout :=
  ⟨0x209ca0,0x209cd0,0x209cad,0x209cc9,0x209ccd,0x209cea,3,14,2,true⟩

def RetryLayout.changed (t : RetryLayout) : List Nat := [0,1,2,6,t.counter.val]

def RetryLayout.failure (t : RetryLayout) (r : Regs) := t.status = true → r[1] = 0xffffffff

def RetryLayout.target (t : RetryLayout) (r : Regs) : Addr :=
  if r[t.mark.val].setWidth 8 = 0 then t.header else t.exhausted

structure Timed (t : RetryLayout) (s : Addr) (x y : View) : Prop where
  path : y.pc = t.stop ∨ y.pc = t.check
  fail : t.failure y.regs
  decreases : y.regs[t.mark.val].setWidth 8 = 0 →
    count y.regs[t.counter.val] < count x.regs[t.counter.val]
  regs : KeepsRegs t.changed x.regs y.regs
  frame : Frame (fun p => ¬ Window s.toNat 24 p) x.ram y.ram

variable {x : View} {s ret : Addr} {n : Nat}

theorem timed (t : RetryLayout) (site : NanoTime.Invocation t.miss ret)
    (counter : t.counter.val ∉ [0,1,2,6])
    (body : ∀ {y : View}, y.pc = ret → GuardCert n y (fun z =>
      Budget t.stop t.check t.counter t.mark y z ∧ t.failure z.regs))
    (ip : x.pc = t.miss) (sp : x.regs[4] = s+24)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat+24 ≤ 0x123fff8)
    (nz : NanoTime.mhz x.ram ≠ 0) :
    GuardCert (19+n) x (Timed t s x) := by
  refine (NanoTime.guarded (s := s) site ip sp lo hi nz).bind ?_
  rintro y ⟨_,tm⟩
  refine (body tm.pc).weaken ?_
  rintro z ⟨post,fail⟩
  have same := tm.regs t.counter.val t.counter.isLt counter
  refine ⟨post.path,fail,?_,?_,by rw [post.ram]; exact tm.frame⟩
  · rw [post.byte,post.left,same]
    exact count_decreases _
  · refine (tm.regs.mono ?_).trans (post.regs.mono ?_) <;>
      simp [RetryLayout.changed]

theorem caps_timed (ip : x.pc = 0x208d1e) (sp : x.regs[4] = s+24)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat+24 ≤ 0x123fff8)
    (nz : NanoTime.mhz x.ram ≠ 0) : GuardCert 24 x (Timed capLayout s x) := by
  refine timed (n := 5) capLayout NanoTime.site208d1e (by decide) ?_ ip sp lo hi nz
  intro y pc
  exact (caps_budget (x := y) pc).weaken fun _ h => ⟨h,by simp [RetryLayout.failure,capLayout]⟩

theorem status_timed (ip : x.pc = 0x209cad) (sp : x.regs[4] = s+24)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat+24 ≤ 0x123fff8)
    (nz : NanoTime.mhz x.ram ≠ 0) : GuardCert 25 x (Timed stsLayout s x) := by
  refine timed (n := 6) stsLayout NanoTime.site209cad (by decide) ?_ ip sp lo hi nz
  intro y pc
  exact (status_budget (x := y) pc).weaken fun _ h => ⟨h.1,fun _ => h.2⟩

end Kernel.Proofs.Direct.NicAdmin.Probe
