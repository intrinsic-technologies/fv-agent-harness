import Harness.Proofs.VmMapCalls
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

variable {j m : Nat}

structure GrowRegs (r : KernelRun) (l : Nat) (s : Fin 16) (sp : Word) (j n : Nat) : Prop where
  ptr : R r l 4 = down sp 56
  bp : R r l 5 = down sp 8
  bx : R r l 3 = proc s
  cur : R r l 12 = vaAt j
  last : R r l 14 = vaAt n

theorem growFirst (o : Ordinary r) (h : Here r k root 0x2010ef)
    (room : Room sp 120) (ps : R r k 4 = down sp 56) (bp : R r k 5 = down sp 8)
    (bx : R r k 3 = proc slot) (first : R r k 15 = vaAt i) (last : R r k 14 = vaAt n)
    (lt : i < n) (data : GrowData r k root slot i n) :
    ∃ l, Here r l root 0x201110 ∧ Maps r k l root slot (down sp 56) i (i+1) ∧ GrowRegs r l slot sp i n := by
  have a : Put r k root 0x2010f2 7 (R r k 3) :=
    put h.bank (Channel.mov64RRStep o h.dest 0x48 0xdf (by decide) rfl bytes2010ef)
  have b : Put r (k+1) root 0x2010f5 6 (R r (k+1) 15) :=
    put a.atEnd.bank (Channel.mov64RRStep o a.atEnd.dest 0x4c 0xfe (by decide) rfl bytes2010f2)
  have pre := a.trail.trans b.trail
  obtain ⟨l,h0,maps,ptr,ok,regs⟩ := mapNext o b.atEnd (room.more 56 (by decide))
    (by rw [b.other 4 (by decide),a.other 4 (by decide),ps])
    (by rw [b.other 7 (by decide),a.val,bx]) (by rw [b.val,a.other 15 (by decide),first])
    0x42e6 bytes2010f5 (by decide) (by decide) data (Maps.start.post pre) (Nat.le_refl _) lt
  have c := op2010fa o h0
  have d : Put r (l+1) root 0x201100 12 (R r (l+1) 15) :=
    put c.atEnd.bank (Channel.mov64RRStep o c.atEnd.dest 0x4d 0xfc (by decide) rfl bytes2010fd)
  obtain ⟨test,hz,_⟩ := Channel.test64SelfStep o d.atEnd.dest 0x48 0xc0 (by decide) rfl rfl bytes201100
  have e : Keep r (l+2) root 0x201103 := keep d.atEnd.bank test
  change cc _ 4 = decide (R r (l+2) 0 = 0) at hz
  rw [d.other 0 (by decide),c.other 0 (by decide),ok] at hz
  have f : Keep r (l+3) root 0x201105 := keep e.atEnd.bank
    (cond8 o e.atEnd.dest 5 0x2b false (by rw [cc,condHolds_5,←condHolds_4,←cc,hz]; rfl)
      bytes201103 (by decide))
  have g : Put r (l+4) root 0x201108 12 (R r (l+4) 15) :=
    put f.atEnd.bank (Channel.mov64RRStep o f.atEnd.dest 0x4d 0xfc (by decide) rfl bytes201105)
  have t := op201108 o g.atEnd
  have post := ((((c.trail.trans d.trail).trans e.trail).trans f.trail).trans g.trail).trans t.trail
  have eq (x : BitVec 5) (ne : x ≠ 12) (ne' : x ≠ 13) : R r (l+6) x = R r l x := by
    rw [t.regs,g.other x ne,f.regs,e.regs,d.other x ne,c.other x ne']
  refine ⟨_,t.atEnd,maps.post post,(eq 4 (by decide) (by decide)).trans ptr,?_,?_,?_,?_⟩
  · rw [eq 5 (by decide) (by decide),regs 5 (by unfold callee; decide) (by decide),
      b.other 5 (by decide),a.other 5 (by decide),bp]
  · rw [eq 3 (by decide) (by decide),regs 3 (by unfold callee; decide) (by decide),
      b.other 3 (by decide),a.other 3 (by decide),bx]
  · rw [t.regs,g.val,f.regs,e.regs,d.other 15 (by decide),c.other 15 (by decide),
      regs 15 (by unfold callee; decide) (by decide),b.other 15 (by decide),a.other 15 (by decide),first]
  · rw [eq 14 (by decide) (by decide),regs 14 (by unfold callee; decide) (by decide),
      b.other 14 (by decide),a.other 14 (by decide),last]

theorem growCheck (o : Ordinary r) (h : Here r k root 0x201110)
    (g : GrowRegs r k slot sp j n) (lt : j < n) (bd : n ≤ 16384) :
    Walk r k (k+4) root (if j+1 < n then 0x201120 else 0x201188) noWrite ∧
    GrowRegs r (k+4) slot sp (j+1) n ∧ (j+1 = n → (R r (k+4) 13).setWidth 8 = 0) := by
  have a := op201110 o h
  obtain ⟨cmp,hf⟩ := Channel.cmp64RRStep o a.atEnd.dest 0x4d 0xf4 (by decide) rfl bytes201117
  have b : Keep r (k+1) root 0x20111a := keep a.atEnd.bank cmp
  change flags _ = cmpSpec (R r (k+1) 12) (R r (k+1) 14) at hf
  rw [a.val,g.cur,vaStep,a.other 14 (by decide),g.last] at hf
  have less : cc (stage r (k+2)) 2 = decide (j+1 < n) := by
    rw [cc,hf,condHolds_2,Refine.cmpSpec_CF,vaNat _ (by omega),vaNat _ bd,Bool.eq_iff_iff,
      decide_eq_true_eq,decide_eq_true_eq]
    omega
  obtain ⟨c,fl⟩ := op20111a o b.atEnd _ less
  have ge : cc (stage r (k+3)) 3 = !(decide (j+1 < n)) := by
    rw [cc,fl,condHolds_3,←condHolds_2,←cc,less]
  have d : Keep r (k+3) root (if j+1 < n then 0x201120 else 0x201188) := by
    by_cases go : j+1 < n
    · rw [ite_eq_left go]
      exact keep c.atEnd.bank (cond8 o c.atEnd.dest 3 0x68 false
        (by rw [ge,decide_eq_true go]; rfl) bytes20111e (by decide))
    · rw [ite_eq_right go]
      exact keep c.atEnd.bank (cond8 o c.atEnd.dest 3 0x68 true
        (by rw [ge,decide_eq_false go]; rfl) bytes20111e (by decide))
  have eq (x : BitVec 5) (ne : x ≠ 12) (ne' : x ≠ 13) : R r (k+4) x = R r k x := by
    rw [d.regs,c.other x ne',b.regs,a.other x ne]
  refine ⟨⟨d.atEnd,((a.trail.trans b.trail).trans c.trail).trans d.trail⟩,
    ⟨(eq 4 (by decide) (by decide)).trans g.ptr,(eq 5 (by decide) (by decide)).trans g.bp,
    (eq 3 (by decide) (by decide)).trans g.bx,?_,(eq 14 (by decide) (by decide)).trans g.last⟩,?_⟩
  · rw [d.regs,c.other 12 (by decide),b.regs,a.val,g.cur,vaStep]
  · intro stop
    rw [d.regs,c.val,lowByte,decide_eq_false (by omega)]
    rfl

theorem growAgain (o : Ordinary r) (h : Here r l root 0x201120)
    (room : Room sp 120) (g : GrowRegs r l slot sp j n)
    (ge : i ≤ j) (lt : j < n) (data : GrowData r k root slot i n)
    (maps : Maps r k l root slot (down sp 56) i j) :
    ∃ m, Here r m root 0x201110 ∧ Maps r k m root slot (down sp 56) i (j+1) ∧ GrowRegs r m slot sp j n := by
  have a : Put r l root 0x201123 7 (R r l 3) :=
    put h.bank (Channel.mov64RRStep o h.dest 0x48 0xdf (by decide) rfl bytes201120)
  have b : Put r (l+1) root 0x201126 6 (R r (l+1) 12) :=
    put a.atEnd.bank (Channel.mov64RRStep o a.atEnd.dest 0x4c 0xe6 (by decide) rfl bytes201123)
  obtain ⟨m,h0,run,ptr,ok,regs⟩ := mapNext o b.atEnd (room.more 56 (by decide))
    (by rw [b.other 4 (by decide),a.other 4 (by decide),g.ptr])
    (by rw [b.other 7 (by decide),a.val,g.bx]) (by rw [b.val,a.other 12 (by decide),g.cur])
    0x42b5 bytes201126 (by decide) (by decide) data (maps.post (a.trail.trans b.trail)) ge lt
  obtain ⟨test,hz,_⟩ := Channel.test64SelfStep o h0.dest 0x48 0xc0 (by decide) rfl rfl bytes20112b
  have c : Keep r m root 0x20112e := keep h0.bank test
  change cc _ 4 = decide (R r m 0 = 0) at hz
  have d : Keep r (m+1) root 0x201110 := keep c.atEnd.bank
    (cond8 o c.atEnd.dest 4 0xe0 true (hz.trans (decide_eq_true ok)) bytes20112e (by decide))
  have eq (x : BitVec 5) (hx : callee x) (ne : x ≠ 4) (x6 : x ≠ 6) (x7 : x ≠ 7) :
      R r (m+2) x = R r l x := by rw [d.regs,c.regs,regs x hx ne,b.other x x6,a.other x x7]
  refine ⟨_,d.atEnd,run.post (c.trail.trans d.trail),?_,?_,?_,?_,?_⟩
  · rw [d.regs,c.regs,ptr]
  · exact (eq 5 (by unfold callee; decide) (by decide) (by decide) (by decide)).trans g.bp
  · exact (eq 3 (by unfold callee; decide) (by decide) (by decide) (by decide)).trans g.bx
  · exact (eq 12 (by unfold callee; decide) (by decide) (by decide) (by decide)).trans g.cur
  · exact (eq 14 (by unfold callee; decide) (by decide) (by decide) (by decide)).trans g.last

theorem growLoop {l j : Nat} (o : Ordinary r) (h : Here r l root 0x201110) (room : Room sp 120)
    (g : GrowRegs r l slot sp j n) (ge : i ≤ j) (lt : j < n) (data : GrowData r k root slot i n)
    (maps : Maps r k l root slot (down sp 56) i (j+1)) :
    ∃ m, Here r m root 0x201188 ∧ Maps r k m root slot (down sp 56) i n ∧
      GrowRegs r m slot sp n n ∧ (R r m 13).setWidth 8 = 0 := by
  obtain ⟨step,g',z⟩ := growCheck o h g lt data.bound
  by_cases go : j+1 < n
  · rw [ite_eq_left go] at step
    obtain ⟨m,h',run,g''⟩ := growAgain o step.atEnd room g' (by omega) go data (maps.post step.trail)
    exact growLoop o h' room g'' (by omega) go data run
  · rw [ite_eq_right go] at step
    have stop : j+1 = n := by omega
    have run := maps.post step.trail
    rw [stop] at run g'
    exact ⟨_,step.atEnd,run,g',z stop⟩
termination_by n-j
decreasing_by omega

end VmClock
end JobChannel.HTTPS.Agent.Low
