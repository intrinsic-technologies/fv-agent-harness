import Harness.Proofs.TxOps

set_option autoImplicit false
set_option maxHeartbeats 4000000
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

namespace Net
open Kernel.Spec.PacketFilter
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow Protected)
variable {l u : Nat} {sp ret w : Word} {P Q : Word → Prop}

namespace Budget

abbrev frames : Word := 0x62a988
abbrev bytesUsed : Word := 0x62a990
abbrev frameLimit : Word := 0x20c3a8
abbrev byteLimit : Word := 0x20c3b0

structure WordAt (r : KernelRun) (k : Nat) (a v : Word) : Prop where
  backed : Backed (M r k) a 8
  low : a.toNat + 8 ≤ 0x1200000
  val : D r k a 64 = v

theorem WordAt.move (v : WordAt r k a w) (t : Trace r k l P)
    (sep : ∀ x, octets a x → ¬ P x) : WordAt r l a w := by
  have hi := v.low
  have same (i : Nat) (lt : i < 8) :=
    t.frame (a + BitVec.ofNat 64 i) (.inl (by rw [small_add (by omega)]; omega))
      (sep _ (by unfold octets; rw [small_add (by omega)]; omega))
  refine ⟨⟨v.backed.lo,v.backed.hi,fun i lt => by rw [same i lt]; exact v.backed.live i lt⟩,
    hi, Eq.trans (memLoad_congr ?_) v.val⟩
  intro i lt
  simp only [memByte, PhysicalMemory.read]
  rw [same i lt]

theorem WordAt.writable (v : WordAt r k a w) : Writable (M r k) a 8 := by
  refine ⟨v.backed,?_⟩
  intro j lt hit
  have bd : 0x1600000 ≤ c6iMetalLayout.pageTables.base.toNat := by decide
  have low := Nat.le_trans bd hit.1
  have hi := v.low
  rw [v.backed.addr lt] at low
  omega

structure Written (r : KernelRun) (k : Nat) (root q a v : Word) : Prop where
  dest : Reached r (k+1) root q
  trace : Trace r k (k+1) (octets a)
  regs : ∀ j, R r (k+1) j = R r k j
  new : WordAt r (k+1) a v

theorem write (o : Ordinary r) (h : Reached r k root p) (src : BitVec 3)
    (off : BitVec 32) (part : Slice p (0x48 :: 0x89 :: (AddrMode.rip off).modrm src ::
      (AddrMode.rip off).tail))
    (eq : p + 7 + off.signExtend 64 = a) (old : WordAt r k a w) :
    Written r k root (p+7) a (R r k (gprNumber 0 0 src)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr : Writable (stage r k).external.ram (p + 7 + off.signExtend 64) 8 := by
    rw [stage_ram,eq]; exact old.writable
  obtain ⟨t, st⟩ := store h (p+7) (reg (stage r k) (gprNumber 0 0 src)) wr
    (mov_m64_r64_effect_step_data p 0x48 (by decide) src (.rip off) trivial rfl rfl)
    (mov_m64_r64_effect_exact_data p 0x48 (by decide) src (.rip off) trivial rfl rfl)
    ⟨h.pc,wr.valid root⟩ part (Lift.applyWrites_mem_external _ _ _) rfl
    (by intro j; simp [movM64R64Effect])
  rw [eq] at st
  have low := old.low
  have eff : EffectAt r k root t (p+7) a (R r k (gprNumber 0 0 src)) := st.toWriteEdge
  have step : quietResult r k t := eff.processor o.booted
  have tr := storedTrace o h.covered eff (by omega)
  refine ⟨step.atNext o eff.ready eff.pc h.covered,tr,fun j => ?_,⟨⟨old.backed.lo,old.backed.hi,?_⟩,low,?_⟩⟩
  · unfold R; rw [step.next o]; exact st.regs j
  · intro i lt
    exact tr.live _ (.inl (by rw [old.backed.addr lt]; omega)) (old.backed.live i lt)
  · refine Eq.trans (memLoad_congr ?_) (memLoad_memStore (M r k) a (v := R r k (gprNumber 0 0 src))
      (by decide) (by decide))
    intro i lt
    change i < 8 at lt
    simp only [memByte,PhysicalMemory.read]
    rw [afterStore o.booted h.covered eff _ (by rw [small_add (by omega)]; omega)]

variable {f b mf mb len : Word}

structure Inputs (r : KernelRun) (k : Nat) (sp ret f b mf mb len : Word) : Prop where
  ptr : R r k 4 = sp
  caller : Contains (M r k) sp ret
  low : ret.toNat < 2^32
  save : Cell (M r k) (sp-8)
  arg : R r k 7 = len
  cf : WordAt r k frames f
  cb : WordAt r k bytesUsed b
  lf : WordAt r k frameLimit mf
  lb : WordAt r k byteLimit mb

def Fits (f b mf mb len : Word) : Prop :=
  f.toNat < mf.toNat ∧ b.toNat ≤ mb.toNat ∧ len.toNat ≤ mb.toNat - b.toNat

def Refuses (f b mf mb len : Word) : Prop :=
  mf.toNat ≤ f.toNat ∨ mb.toNat < b.toNat ∨ mb.toNat - b.toNat < len.toNat

def counters (x : Word) := octets frames x ∨ octets bytesUsed x

def mask (sp : Word) (paid : Bool) (x : Word) :=
  octets (sp-8) x ∨ (paid = true ∧ counters x)

structure Result (r : KernelRun) (k l : Nat) (root sp ret f b mf mb len : Word)
    (paid : Bool) : Prop where
  dest : Reached r l root ret
  trace : Trace r k l (mask sp paid)
  stack : R r l 4 = sp+8
  restored : R r l 5 = R r k 5
  result : R r l 0 = if paid then 1 else 0
  count : (D r l frames 64).toNat = f.toNat + (if paid then 1 else 0)
  total : (D r l bytesUsed 64).toNat = b.toNat + (if paid then len.toNat else 0)
  valid : f.toNat ≤ mf.toNat ∧ b.toNat ≤ mb.toNat →
    (D r l frames 64).toNat ≤ mf.toNat ∧ (D r l bytesUsed 64).toNat ≤ mb.toNat
  mono : f.toNat ≤ (D r l frames 64).toNat ∧ b.toNat ≤ (D r l bytesUsed 64).toNat

private theorem stackApart (inp : Inputs r k sp ret f b mf mb len) :
    (sp-8).toNat + 8 = sp.toNat := by
  have lo := inp.caller.lo
  have hi := inp.caller.hi
  rw [BitVec.toNat_sub_of_le (by change 8 ≤ sp.toNat; omega)]
  change sp.toNat - 8 + 8 = _
  omega

private theorem finish {paid : Bool} {nf nb : Word}
    (o : Ordinary r) (inp : Inputs r k sp ret f b mf mb len)
    (save : Pushed r k root 0x2077e1 (sp-8) (R r k 5))
    (tr : Trace r k (k+1) (octets (sp-8)))
    (body : Trace r (k+1) l (fun x => paid = true ∧ counters x))
    (h : Reached r l root 0x20782e) (ptr : R r l 4 = sp-8)
    (ans : R r l 0 = if paid then 1 else 0)
    (cf : WordAt r l frames nf) (cb : WordAt r l bytesUsed nb)
    (count : nf.toNat = f.toNat + (if paid then 1 else 0))
    (total : nb.toNat = b.toNat + (if paid then len.toNat else 0))
    (bound : paid = true → Fits f b mf mb len) :
    Result r k (l+2) root sp ret f b mf mb len paid := by
  have apart := stackApart inp
  have base := inp.save.lo
  have allTr : Trace r k l (mask sp paid) :=
    (tr.allow (Q := mask sp paid) (fun _ => Or.inl)).trans (body.allow fun _ => Or.inr)
  have small (x : Word) (cx : counters x) : x.toNat < 0x1200000 := by
    have h1 := cf.low
    have h2 := cb.low
    unfold counters octets at cx; omega
  have saved := body.slot (a := sp-8) (w := R r k 5) ⟨save.keep save.entry,save.top⟩ (by
    intro x hx wr; have := small x wr.2; unfold octets at hx; omega)
  have caller := allTr.slot inp.caller (by
    intro x hx wr; unfold octets at hx
    rcases wr with a|a
    · unfold octets at a; omega
    · have := small x a.2; omega)
  obtain ⟨popBP,pt⟩ := Net.pop o h ptr saved 0x5d (by unfold PopOpcode; decide) (by decide) code20782e
  have retStep := Net.leave o popBP.dest (popBP.ptr.trans (BitVec.sub_add_cancel ..))
    (caller.move pt.below) inp.low code20782f
  have tail := pt.trans retStep.trace
  have eqF := (cf.move tail (fun _ _ => id)).val
  have eqB := (cb.move tail (fun _ _ => id)).val
  refine ⟨retStep.dest,allTr.afterStep tail,retStep.val,
    (retStep.other 5 (by decide)).trans popBP.val,
    (retStep.other 0 (by decide)).trans ((popBP.regs 0 (by decide) (by decide)).trans ans),
    by rw [eqF]; exact count, by rw [eqB]; exact total, ?_, ?_⟩
  · rw [eqF,eqB,count,total]
    cases paid
    · simp
    · have := bound rfl; unfold Fits at this; simp; omega
  · rw [eqF,eqB,count,total]; omega

private theorem offStack (c : Cell (M r k) a) (v : WordAt r k p w) :
    ∀ x, octets p x → ¬ octets a x := by
  have := c.lo
  have := v.low
  unfold octets; intro x; omega

private theorem borrow (w : Word) (c : Bool) :
    decide ((mergeGPR 8 (if c then 1 else 0) w).setWidth 8 = 0) = !c := by
  rw [X86Proofs.Refine.setWidth_mergeGPR _ _ (Nat.le_refl _) (by decide),BitVec.setWidth_eq]
  cases c <;> rfl

def Outcome (r : KernelRun) (k : Nat) (root sp ret f b mf mb len : Word) :=
  (Fits f b mf mb len ∧ Result r k (k+21) root sp ret f b mf mb len true) ∨
  (Refuses f b mf mb len ∧ ∃ n, (n = 12 ∨ n = 14 ∨ n = 16) ∧
    Result r k (k+n) root sp ret f b mf mb len false)

theorem run (o : Ordinary r) (h : Reached r k root 0x2077e0)
    (inp : Inputs r k sp ret f b mf mb len) :
    Outcome r k root sp ret f b mf mb len := by
  obtain ⟨s,t⟩ := Net.push o h (a := sp-8) (by change R r k 4 - 8 = _; rw [inp.ptr]) inp.save 0x55 (by unfold PushOpcode; decide) code2077e0
  have vf := inp.cf.move t (offStack inp.save inp.cf)
  have vb := inp.cb.move t (offStack inp.save inp.cb)
  have lf := inp.lf.move t (offStack inp.save inp.lf)
  have lb := inp.lb.move t (offStack inp.save inp.lb)
  have reject (j : Nat) (cost : j+2 = 12 ∨ j+2 = 14 ∨ j+2 = 16)
      (reason : Refuses f b mf mb len) (tr : Trace r (k+1) (k+j) noneAt)
      (pc : Reached r (k+j) root 0x20782e) (ptr : R r (k+j) 4 = sp-8)
      (ax : R r (k+j) 0 = 0) : Outcome r k root sp ret f b mf mb len := by
    refine .inr ⟨reason,j+2,cost,?_⟩
    rw [← Nat.add_assoc]
    exact finish (paid := false) o inp s t tr.free pc ptr ax
      (vf.move tr (fun _ _ => id)) (vb.move tr (fun _ _ => id)) rfl rfl (by intro no; cases no)
  have s2 := op2077e1 o s.dest
  have f2 := vf.move s2.trace (fun _ _ => id)
  have s3 := op2077e4 o s2.dest rfl f2.backed f2.val
  have t3 := s2.trace.trans s3.trace
  have b3 := vb.move t3 (fun _ _ => id)
  have s4 := op2077eb o s3.dest rfl b3.backed b3.val
  have t4 := t3.trans s4.trace
  have m4 := lb.move t4 (fun _ _ => id)
  have s5 := op2077f2 o s4.dest rfl m4.backed m4.val
  obtain ⟨s6,cf⟩ := op2077f9 o s5.dest
  rw [s5.val,s5.other 1 (by decide),s4.val] at cf
  have s7 := op2077fc o s6.dest
  have s8 := op207800 o s7.dest
  have t8 := (((t4.trans s5.trace).trans s6.trace).trans s7.trace).trans s8.trace
  have m8 := lf.move t8 (fun _ _ => id)
  obtain ⟨s9,fg⟩ := op207802 o s8.dest rfl m8.backed m8.val
  have t9 := t8.trans s9.trace
  have dx8 : R r (k+8) 2 = f := by rw [s8.other 2 (by decide), s7.other 2 (by decide), s6.other 2 (by decide), s5.other 2 (by decide), s4.other 2 (by decide), s3.val]
  have sp9 : R r (k+9) 4 = sp-8 := by
    rw [s9.regs 4, s8.other 4 (by decide), s7.other 4 (by decide), s6.other 4 (by decide), s5.other 4 (by decide), s4.other 4 (by decide), s3.other 4 (by decide), s2.other 4 (by decide), show R r (k+1) 4 = sp-8 from s.ptr]
  have ax9 := (s9.regs 0).trans s8.val
  have a : cc (stage r (k+9)) 3 = !decide (f.toNat < mf.toNat) := by rw [cc,fg,dx8]; rfl
  by_cases hf : f.toNat < mf.toNat
  case neg =>
    have j := Net.cond8 o s9.dest 3 0x23 true (by rw [a]; simp [hf]) code207809 (by decide)
    exact reject 10 (by decide) (.inl (by omega)) (t9.trans j.trace) j.dest
      ((j.regs 4).trans sp9) ((j.regs 0).trans ax9)
  have s10 := Net.cond8 o s9.dest 3 0x23 false (by rw [a]; simp [hf]) code207809 (by decide)
  obtain ⟨s11,z⟩ := op20780b o s10.dest
  rw [s10.regs 8,s9.regs 8,s8.other 8 (by decide),s7.val,borrow,cf] at z
  have d : cc (stage r (k+11)) 5 = decide (mb.toNat < b.toNat) := by
    rw [cc,condHolds_5,←condHolds_4,←cc,z,Bool.not_not]
  have t11 := (t9.trans s10.trace).trans s11.trace
  have sp11 := (s11.regs 4).trans ((s10.regs 4).trans sp9)
  have ax11 := (s11.regs 0).trans ((s10.regs 0).trans ax9)
  by_cases hb : mb.toNat < b.toNat
  · have j := Net.cond8 o s11.dest 5 0x1e true (by rw [d]; simp [hb]) code20780e (by decide)
    exact reject 12 (by decide) (.inr (.inl hb)) (t11.trans j.trace) j.dest
      ((j.regs 4).trans sp11) ((j.regs 0).trans ax11)
  have s12 := Net.cond8 o s11.dest 5 0x1e false (by rw [d]; simp [hb]) code20780e (by decide)
  obtain ⟨s13,g⟩ := op207810 o s12.dest
  have di12 : R r (k+12) 7 = len := by
    rw [s12.regs 7, s11.regs 7, s10.regs 7, s9.regs 7, s8.other 7 (by decide), s7.other 7 (by decide), s6.other 7 (by decide), s5.other 7 (by decide), s4.other 7 (by decide), s3.other 7 (by decide), s2.other 7 (by decide), show R r (k+1) 7 = R r k 7 from s.regs 7 (by decide),inp.arg]
  have si12 : R r (k+12) 6 = mb-b := by
    rw [s12.regs 6, s11.regs 6, s10.regs 6, s9.regs 6, s8.other 6 (by decide), s7.other 6 (by decide), s6.val,s5.val,s5.other 1 (by decide),s4.val]
  have c : cc (stage r (k+13)) 2 = decide (mb.toNat - b.toNat < len.toNat) := by
    rw [cc,g,di12,si12]
    change decide ((mb-b).toNat < len.toNat) = _
    rw [BitVec.toNat_sub_of_le (by change b.toNat ≤ mb.toNat; omega)]
  have t13 := (t11.trans s12.trace).trans s13.trace
  have sp13 := (s13.regs 4).trans ((s12.regs 4).trans sp11)
  by_cases hl : mb.toNat - b.toNat < len.toNat
  · have j := Net.cond8 o s13.dest 2 0x19 true (by rw [c]; simp [hl]) code207813 (by decide)
    exact reject 14 (by decide) (.inr (.inr hl)) (t13.trans j.trace) j.dest
      ((j.regs 4).trans sp13) (by rw [j.regs,s13.regs,s12.regs,ax11])
  have s14 := Net.cond8 o s13.dest 2 0x19 false (by rw [c]; simp [hl]) code207813 (by decide)
  have s15 := op207815 o s14.dest
  have t15 := (t13.trans s14.trace).trans s15.trace
  have s16 := write o s15.dest 2 0x423169 code207818 rfl (vf.move t15 (fun _ _ => id))
  have dx15 : R r (k+15) 2 = f+1 := by rw [s15.val,s14.regs 2, s13.regs 2, s12.regs 2, s11.regs 2, s10.regs 2, s9.regs 2, dx8]
  have c16 : WordAt r (k+16) frames (f+1) := by rw [←dx15]; exact s16.new
  have s17 := op20781f o s16.dest
  have t17 := (t15.beforeStep s16.trace).afterStep s17.trace
  have b17 := vb.move t17 (by
    intro x hx hy
    change 0x62a990 ≤ x.toNat ∧ x.toNat < 0x62a990+8 at hx
    change 0x62a988 ≤ x.toNat ∧ x.toNat < 0x62a988+8 at hy
    omega)
  have s18 := write o s17.dest 1 0x423167 code207822 rfl b17
  have cx17 : R r (k+17) 1 = b+len := by
    rw [s17.val,s16.regs 1, s15.other 1 (by decide), s14.regs 1, s13.regs 1, s12.regs 1, s11.regs 1, s10.regs 1, s9.regs 1, s8.other 1 (by decide), s7.other 1 (by decide), s6.other 1 (by decide), s5.other 1 (by decide), s4.val,s16.regs 7, s15.other 7 (by decide), s14.regs 7, s13.regs 7, di12]
  have c18 : WordAt r (k+18) bytesUsed (b+len) := by rw [←cx17]; exact s18.new
  have s19 := op207829 o s18.dest
  have t19 := s18.trace.afterStep s19.trace
  have f19 := (c16.move s17.trace (fun _ _ => id)).move t19 (by
    intro x hx hy
    change 0x62a988 ≤ x.toNat ∧ x.toNat < 0x62a988+8 at hx
    change 0x62a990 ≤ x.toNat ∧ x.toNat < 0x62a990+8 at hy
    omega)
  have sp19 : R r (k+19) 4 = sp-8 := by rw [s19.other 4 (by decide), s18.regs 4, s17.other 4 (by decide), s16.regs 4, s15.other 4 (by decide), s14.regs 4, sp13]
  have fits : Fits f b mf mb len := ⟨hf,by omega,by omega⟩
  refine .inl ⟨fits,finish (paid := true) o inp s t
    ((t17.allow (fun _ h => ⟨rfl,Or.inl h⟩)).trans (t19.allow fun _ h => ⟨rfl,Or.inr h⟩))
    s19.dest sp19 s19.val f19 (c18.move s19.trace (fun _ _ => id)) ?_ ?_ (fun _ => fits)⟩
  · rw [BitVec.toNat_add]; change (f.toNat + 1) % 2^64 = f.toNat + 1
    exact Nat.mod_eq_of_lt (by omega)
  · rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)

end Budget
end Net
open Net Net.Budget
variable {sp ret : Word}
variable {f b mf mb len : Word}

theorem tx_budget_charge (o : Ordinary r) (h : Reached r k root 0x2077e0)
    (inp : Inputs r k sp ret f b mf mb len) :
    Outcome r k root sp ret f b mf mb len := Budget.run o h inp

theorem tx_budget_charge_accept (o : Ordinary r) (h : Reached r k root 0x2077e0)
    (inp : Inputs r k sp ret f b mf mb len) (ok : Fits f b mf mb len) :
    Budget.Result r k (k+21) root sp ret f b mf mb len true := by
  rcases tx_budget_charge o h inp with yes | ⟨no,_⟩
  · exact yes.2
  unfold Fits at ok
  unfold Refuses at no
  omega

theorem tx_budget_charge_reject (o : Ordinary r) (h : Reached r k root 0x2077e0)
    (inp : Inputs r k sp ret f b mf mb len) (no : Refuses f b mf mb len) :
    ∃ n, (n = 12 ∨ n = 14 ∨ n = 16) ∧ Budget.Result r k (k+n) root sp ret f b mf mb len false := by
  rcases tx_budget_charge o h inp with ⟨yes,_⟩ | no'
  · unfold Fits at yes
    unfold Refuses at no
    omega
  exact no'.2

end JobChannel.HTTPS.Agent.Low
