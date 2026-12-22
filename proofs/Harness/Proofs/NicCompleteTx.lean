import Harness.Proofs.NicShutdown

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace JobChannel.HTTPS.Agent.Low.NicDone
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

open Kernel.Spec.PacketFilter
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow Protected StackPart)
variable {l u : Nat} {sp ret w : Word} {P Q : Word → Prop}
open NicSys
variable {len : Word}

variable {hd : H} {start : Word} {fuel : Nat} {ok : Bool}

def cqOffset (hd : H) := ((hd.setWidth 8).setWidth 64 <<< 3)
theorem cqOffsetBound (hd : H) : (cqOffset hd).toNat ≤ 2040 := by
  unfold cqOffset
  simp only [BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,Nat.shiftLeft_eq]; omega

def cqAddr (hd : H) : Word := 0x1603000 + cqOffset hd
theorem cqBounds (hd : H) : 0x1603000 ≤ (cqAddr hd).toNat ∧ (cqAddr hd).toNat + 8 ≤ 0x1603800 := by
  have b := cqOffsetBound hd
  unfold cqAddr
  rw [BitVec.toNat_add]
  change 0x1603000 ≤ (0x1603000 + _) % _ ∧ (0x1603000 + _) % _ + _ ≤ _
  omega

def MatchPhase (r : KernelRun) (k : Nat) (hd : H) :=
  (D r k (cqAddr hd + 3) 8).getLsbD 0 = !(hd.getLsbD 8)

def ValidFields (r : KernelRun) (k : Nat) (hd : H) :=
  D r k (cqAddr hd) 16 = 0 ∧
  D r (k+2) (cqAddr hd+2) 8 = 0 ∧ D r (k+4) (cqAddr hd+4) 16 = 0

structure Locals (r : KernelRun) (k : Nat) (sp len : Word) : Prop where
  ptr : R r k 4 = sp-56
  bp : R r k 5 = sp-8
  bx : R r k 3 = len

structure PollRegs (r : KernelRun) (k : Nat) (sp len start : Word) (hd : H) (fuel : Nat) : Prop
    extends Locals r k sp len where
  base : R r k 15 = 0x1603000
  slot : R r k 12 = (hd.setWidth 8).setWidth 64
  time : R r k 14 = start
  count : R r k 13 = BitVec.ofNat 64 fuel
  head : D r k txHead 16 = hd

theorem lowTest (v : Byte) : decide (v &&& 1 = 0) = !(v.getLsbD 0) := by
  have one : v &&& 1 = (if v.getLsbD 0 then 1 else 0) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    by_cases e : i = 0
    · subst i
      rw [BitVec.getLsbD_and]
      cases v.getLsbD 0 <;> rfl
    · split <;> simp [e]
  rw [one]
  cases v.getLsbD 0 <;> decide

theorem checkPhase (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x209610)
    (s : PollRegs r k sp len start hd fuel) (take : Bool)
    (test : decide ((D r k (cqAddr hd + 3) 8).getLsbD 0 = !(hd.getLsbD 8)) = take) :
    Reached r (k+6) root (if take then 0x209644 else 0x209627) ∧
    Trace r k (k+6) noneAt ∧ PollRegs r (k+6) sp len start hd fuel := by
  have stackMax := stackFloor_max
  have bd := cqBounds hd
  have add : (cqAddr hd+3).toNat = (cqAddr hd).toNat+3 := by
    simp [BitVec.toNat_add]; omega
  obtain ⟨a,fa⟩ := op209610 o h (a := cqAddr hd+3) (by rw [s.base,s.slot]; rfl)
    (env.live h (by unfold DonePC; decide) _ _ (.inl ⟨by omega,by omega⟩)) rfl
  have b := op209616 o a.dest
  have high : D r (k+2) 0x62a9e5 8 = hd.extractLsb' 8 8 := by
    rw [noLoad (a.trace.trans b.trace) o _ _ (by decide),←s.head]
    exact (X86Proofs.Refine.extractLsb'_memLoad (M r k) txHead (n := 16) 8 8
      (by decide) (by decide) (by decide)).symm
  obtain ⟨c,fc⟩ := op209619 o b.dest rfl (env.live b.dest (by unfold DonePC; decide) _ _ (by unfold Region; decide)) high
  have d := op209620 o c.dest
  obtain ⟨e,fe⟩ := op209623 o d.dest
  have f := op209625 o e.dest take (by
    rw [cc,fe,cmpNE,d.other 0 (by decide),c.regs 0,b.val,d.val,mergeByte,mergeByte,fa,fc,
      lowTest,lowTest,BitVec.getLsbD_extractLsb',←test]
    change decide ((if !(D r k (cqAddr hd+3) 8).getLsbD 0 then 1 else 0 : Byte) ≠
      (if !(hd.getLsbD 8) then 1 else 0)) = _
    cases (D r k (cqAddr hd+3) 8).getLsbD 0 <;> cases hd.getLsbD 8 <;> decide)
  have tr := ((((a.trace.trans b.trace).trans c.trace).trans d.trace).trans e.trace).trans f.trace
  have keep (j : BitVec 5) (h0 : j ≠ 0) (h1 : j ≠ 1) : R r (k+6) j = R r k j := by
    rw [f.regs j,e.regs j,d.other j h1,c.regs j,b.other j h0,a.regs j]
  refine ⟨f.dest,tr,⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,(noLoad tr o _ _ (by decide)).trans s.head⟩⟩
  · exact (keep _ (by decide) (by decide)).trans s.ptr
  · exact (keep _ (by decide) (by decide)).trans s.bp
  · exact (keep _ (by decide) (by decide)).trans s.bx
  · exact (keep _ (by decide) (by decide)).trans s.base
  · exact (keep _ (by decide) (by decide)).trans s.slot
  · exact (keep _ (by decide) (by decide)).trans s.time
  · exact (keep _ (by decide) (by decide)).trans s.count

structure Branch (r : KernelRun) (k l : Nat) (root sp len pc : Word) : Prop where
  dest : Reached r l root pc
  tr : Trace r k l (StackPart (sp-56))
  regs : Locals r l sp len

theorem Branch.prepend {pc : Word} (b : Branch r l u root sp len pc)
    (t : Trace r k l (StackPart (sp-56))) : Branch r k u root sp len pc := ⟨b.dest,t.trans b.tr,b.regs⟩

theorem checkFields (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x209644)
    (s : PollRegs r k sp len start hd fuel) :
    (ValidFields r k hd ∧ Branch r k (k+6) root sp len 0x209680) ∨
    (¬ValidFields r k hd ∧ ∃ j, Branch r k j root sp len 0x20965d) := by
  have stackMax := stackFloor_max
  have bd := cqBounds hd
  obtain ⟨b,fb⟩ := op209644 o h (a := cqAddr hd)
    (by rw [s.base,s.slot]; exact BitVec.add_zero _)
    (env.live h (by unfold DonePC; decide) _ _ (.inl ⟨by omega,by omega⟩)) rfl
  have endAt {j : Nat} {pc : Word} (dest : Reached r j root pc) (t : Trace r k j noneAt)
      (regs : ∀ d, R r j d = R r k d) : Branch r k j root sp len pc :=
    ⟨dest,t.free,⟨(regs _).trans s.ptr,(regs _).trans s.bp,(regs _).trans s.bx⟩⟩
  by_cases x : D r k (cqAddr hd) 16 = 0
  case neg =>
    have c := op20964a o b.dest true (by rw [cc,fb,cmpNE]; exact decide_eq_true x)
    exact .inr ⟨fun z => x z.1,_,endAt c.dest (b.trace.trans c.trace)
      (fun j => by rw [c.regs j,b.regs j])⟩
  have c := op20964a o b.dest false (by rw [cc,fb,cmpNE,x]; decide)
  have keep (j : BitVec 5) : R r (k+2) j = R r k j := by rw [c.regs j,b.regs j]
  have t := b.trace.trans c.trace
  have add2 : (cqAddr hd+2).toNat = (cqAddr hd).toNat+2 := by
    simp [BitVec.toNat_add]; omega
  obtain ⟨d,fd⟩ := op20964c o c.dest (a := cqAddr hd+2)
    (by rw [keep 15,keep 12,s.base,s.slot]; rfl)
    (env.live c.dest (by unfold DonePC; decide) _ _ (.inl ⟨by omega,by omega⟩)) rfl
  by_cases y : D r (k+2) (cqAddr hd+2) 8 = 0
  case neg =>
    have e := op209652 o d.dest true (by rw [cc,fd,cmpNE]; exact decide_eq_true y)
    exact .inr ⟨fun z => y z.2.1,_,endAt e.dest ((t.trans d.trace).trans e.trace)
      (fun j => by rw [e.regs j,d.regs j,keep j])⟩
  have e := op209652 o d.dest false (by rw [cc,fd,cmpNE,y]; decide)
  have keep' (j : BitVec 5) : R r (k+4) j = R r k j := by rw [e.regs j,d.regs j,keep j]
  have add4 : (cqAddr hd+4).toNat = (cqAddr hd).toNat+4 := by
    simp [BitVec.toNat_add]; omega
  obtain ⟨f,ff⟩ := op209654 o e.dest (a := cqAddr hd+4)
    (by rw [keep' 15,keep' 12,s.base,s.slot]; rfl)
    (env.live e.dest (by unfold DonePC; decide) _ _ (.inl ⟨by omega,by omega⟩)) rfl
  have tf := ((t.trans d.trace).trans e.trace).trans f.trace
  by_cases z : D r (k+4) (cqAddr hd+4) 16 = 0
  · have g := op20965b o f.dest true (by rw [cc,ff,cmpE]; exact decide_eq_true z)
    exact .inl ⟨⟨x,y,z⟩,endAt g.dest (tf.trans g.trace) (fun j => by rw [g.regs j,f.regs j,keep' j])⟩
  · have g := op20965b o f.dest false (by rw [cc,ff,cmpE]; exact decide_eq_false z)
    exact .inr ⟨fun t => z t.2.2,_,endAt g.dest (tf.trans g.trace)
      (fun j => by rw [g.regs j,f.regs j,keep' j])⟩

private theorem clockCall (o : Ordinary r) (env : Env r root) (h : Reached r k root p)
    (room : Room sp) (ps : R r k 4 = sp-56)
    (call : Ordinary r → Reached r k root p → R r k 4 - 8 = sp-64 → Cell (M r k) (sp-64) →
      Pushed r k root 0x206d60 (sp-64) ret ∧ Trace r k (k+1) (octets (sp-64)))
    (pc : DonePC p) (low : ret.toNat < 2^32) :
    AbiReturn r k (k+19) root (sp-64) ret (clockValue r (k+1)) (StackPart (sp-56)) := by
  have stackMin := stackFloor_min
  have ⟨lo,hi⟩ := room
  have off : (sp-64).toNat = sp.toNat-64 := subNat sp 64 (by omega)
  have off' : (sp-56).toNat = sp.toNat-56 := subNat sp 56 (by omega)
  obtain ⟨a,ta⟩ := call o h (by rw [ps,BitVec.sub_sub]; rfl) (env.cell h pc _ (by omega) (by omega))
  have z := clock_now_ns o env a.dest (pushPtr a) a.top (by omega) (by omega) low
  refine ⟨⟨z.dest,?_,z.stack,z.val⟩,⟨z.saved.bx.trans (pushRegs a _ (by decide)),
    z.saved.bp.trans (pushRegs a _ (by decide)),z.saved.r12.trans (pushRegs a _ (by decide)),
    z.saved.r13.trans (pushRegs a _ (by decide)),z.saved.r14.trans (pushRegs a _ (by decide)),
    z.saved.r15.trans (pushRegs a _ (by decide))⟩⟩
  apply (ta.join z.trace).allow
  unfold octets StackPart
  omega

theorem afterClock : sp-64+8 = sp-56 := by
  rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl

def Elapsed (r : KernelRun) (k : Nat) (start : Word) :=
  (clockValue r (k+1) - start).toNat

private theorem counterFacts (fuel : Nat) (bd : fuel < 1000000) :
    ((BitVec.ofNat 64 fuel).setWidth 32).toNat = fuel ∧
    (fuel ≠ 0 → ((BitVec.ofNat 64 fuel).setWidth 32 - 1).setWidth 64 = BitVec.ofNat 64 (fuel-1)) := by
  simp only [←BitVec.toNat_inj,BitVec.toNat_setWidth,BitVec.toNat_sub,BitVec.toNat_ofNat,show (1 : B).toNat = 1 from rfl]
  omega

theorem checkDelay (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x209627)
    (room : Room sp) (s : PollRegs r k sp len start hd fuel) (bound : fuel < 1000000) :
    ((10000000 ≤ Elapsed r k start ∨ fuel = 0) ∧ ∃ j, Branch r k j root sp len 0x20965d) ∨
    (Elapsed r k start < 10000000 ∧ fuel ≠ 0 ∧ Reached r (k+26) root 0x209610 ∧
     Trace r k (k+26) (StackPart (sp-56)) ∧ PollRegs r (k+26) sp len start hd (fuel-1)) := by
  have stackMin := stackFloor_min
  have z := clockCall o env h room s.ptr (ret := 0x20962c) op209627 (by unfold DonePC; decide) (by decide)
  have a := op20962c o z.dest
  obtain ⟨b,fb⟩ := op20962f o a.dest
  have c := op209633 o b.dest
  obtain ⟨d,fd⟩ := op209636 o c.dest
  have tr := (((z.trace.afterStep a.trace).afterStep b.trace).afterStep c.trace).afterStep d.trace
  have pos := z.stack.trans (afterClock (sp := sp))
  have now : cc (stage r (k+23)) 7 = decide (10000000 ≤ Elapsed r k start) := by
    rw [cc,fd,cmpA,c.other 0 (by decide),b.other 0 (by decide),a.val,z.val,z.saved.r14,s.time]
    rfl
  have keep (j : BitVec 5) (n0 : j ≠ 0) (n1 : j ≠ 1) (n13 : j ≠ 13) :
      R r (k+23) j = R r (k+19) j := by
    rw [d.regs j,c.other j n1,b.other j n13,a.other j n0]
  have loc : Locals r (k+23) sp len :=
    ⟨(keep _ (by decide) (by decide) (by decide)).trans pos,
     (keep _ (by decide) (by decide) (by decide)).trans (z.saved.bp.trans s.bp),
     (keep _ (by decide) (by decide) (by decide)).trans (z.saved.bx.trans s.bx)⟩
  by_cases elapsed : 10000000 ≤ Elapsed r k start
  · have e := op20963c o d.dest true (now.trans (decide_eq_true elapsed))
    exact .inl ⟨.inl elapsed,_,e.dest,tr.afterStep e.trace,⟨(e.regs _).trans loc.ptr,
      (e.regs _).trans loc.bp,(e.regs _).trans loc.bx⟩⟩
  have e := op20963c o d.dest false (now.trans (decide_eq_false elapsed))
  obtain ⟨f,ff⟩ := op20963e o e.dest
  have carry : cc (stage r (k+25)) 4 = decide (fuel ≠ 0) := by
    rw [ff,BitVec.and_self,e.regs 1,d.regs 1,c.val,mergeByte,fb,a.other 13 (by decide),
      z.saved.r13,s.count,(counterFacts fuel bound).1]
    by_cases lt : fuel < 1
    · rw [decide_eq_true lt,decide_eq_false (show ¬fuel ≠ 0 by omega)]
      rfl
    · rw [decide_eq_false lt,decide_eq_true (show fuel ≠ 0 by omega)]
      rfl
  have tr' := (tr.afterStep e.trace).afterStep f.trace
  by_cases zero : fuel = 0
  · have g := op209640 o f.dest false (carry.trans (decide_eq_false (by simp [zero])))
    have i := op209642 o g.dest
    have same (j) : R r (k+27) j = R r (k+23) j := by rw [i.regs j,g.regs j,f.regs j,e.regs j]
    exact .inl ⟨.inr zero,_,i.dest,(tr'.afterStep g.trace).afterStep i.trace,⟨(same _).trans loc.ptr,
      (same _).trans loc.bp,(same _).trans loc.bx⟩⟩
  have g := op209640 o f.dest true (carry.trans (decide_eq_true zero))
  have same (j) : R r (k+26) j = R r (k+23) j := by rw [g.regs j,f.regs j,e.regs j]
  have tg := tr'.afterStep g.trace
  refine .inr ⟨by omega,zero,g.dest,tg,⟨⟨(same _).trans loc.ptr,(same _).trans loc.bp,(same _).trans loc.bx⟩,
    ?_,?_,?_,?_,(scratchLoad o tg (by decide)).trans s.head⟩⟩
  · rw [same,keep 15 (by decide) (by decide) (by decide),z.saved.r15,s.base]
  · rw [same,keep 12 (by decide) (by decide) (by decide),z.saved.r12,s.slot]
  · rw [same,keep 14 (by decide) (by decide) (by decide),z.saved.r14,s.time]
  · rw [same,d.regs 13,c.other 13 (by decide),b.val,a.other 13 (by decide),z.saved.r13,s.count]
    exact (counterFacts fuel bound).2 zero

def Retry (r : KernelRun) (k : Nat) (root start : Word) (hd : H) :=
  Reached r k root 0x209610 ∧ ¬MatchPhase r k hd ∧ Elapsed r (k+6) start < 10000000

def PollPath (r : KernelRun) (k : Nat) (root start : Word) (hd : H) (fuel : Nat) (ok : Bool) :=
  ∃ i, i ≤ fuel ∧ (∀ j, j < i → Retry r (k+32*j) root start hd) ∧
    let t := k+32*i
    Reached r t root 0x209610 ∧
    ((MatchPhase r t hd ∧ (ok = true ↔ ValidFields r (t+6) hd)) ∨
     (¬MatchPhase r t hd ∧ ok = false ∧ (10000000 ≤ Elapsed r (t+6) start ∨ i = fuel)))

theorem pollLoop (o : Ordinary r) (env : Env r root) (room : Room sp)
    (h : Reached r k root 0x209610)
    (s : PollRegs r k sp len start hd fuel) (limit : fuel < 1000000) :
    ∃ l ok, Branch r k l root sp len (if ok then 0x209680 else 0x20965d) ∧
      PollPath r k root start hd fuel ok := by
  have stackMin := stackFloor_min
  induction fuel using Nat.strongRecOn generalizing k with
  | ind fuel ih =>
    by_cases ready : MatchPhase r k hd
    · obtain ⟨a,ta,sa⟩ := checkPhase o env h s true (decide_eq_true ready)
      rcases checkFields o env a sa with ⟨good,b⟩|⟨bad,j,b⟩
      · exact ⟨_,true,b.prepend ta.free,0,Nat.zero_le _,by intros; omega,h,
          .inl ⟨ready,⟨fun _ => good,fun _ => rfl⟩⟩⟩
      · exact ⟨j,false,b.prepend ta.free,0,Nat.zero_le _,by intros; omega,h,
          .inl ⟨ready,⟨fun t => False.elim (Bool.false_ne_true t),fun t => False.elim (bad t)⟩⟩⟩
    obtain ⟨a,ta,sa⟩ := checkPhase o env h s false (decide_eq_false ready)
    rcases checkDelay o env a room sa limit with ⟨why,j,b⟩|⟨short,more,c,tc,sc⟩
    · exact ⟨j,false,b.prepend ta.free,0,Nat.zero_le _,by intros; omega,h,
        .inr ⟨ready,rfl,why.imp_right Eq.symm⟩⟩
    obtain ⟨l,ok,b,i,bd,prev,term⟩ := ih (fuel-1) (by omega) c sc (by omega)
    refine ⟨l,ok,b.prepend (ta.beforeStep tc),i+1,by omega,?_,?_⟩
    · intro j hj
      cases j with
      | zero => exact ⟨h,ready,short⟩
      | succ j =>
        rw [show k+32*(j+1) = k+6+26+32*j by omega]
        exact prev j (by omega)
    · rw [show k+32*(i+1) = k+6+26+32*i by omega]
      exact ⟨term.1,term.2.imp_right fun z => ⟨z.1,z.2.1,z.2.2.imp_right fun _ => by omega⟩⟩

private theorem saveFrame (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x2095e0)
    (room : Room sp) (ps : R r k 4 = sp) (di : R r k 7 = len) :
    Reached r (k+9) root 0x2095f1 ∧ Trace r k (k+9) (StackPart sp) ∧
      Locals r (k+9) sp len := by
  have stackMin := stackFloor_min
  have ⟨lo,hi⟩ := room
  have off8 : (sp-8).toNat = sp.toNat-8 := subNat sp 8 (by omega)
  have off16 : (sp-16).toNat = sp.toNat-16 := subNat sp 16 (by omega)
  have off24 : (sp-24).toNat = sp.toNat-24 := subNat sp 24 (by omega)
  have off32 : (sp-32).toNat = sp.toNat-32 := subNat sp 32 (by omega)
  have off40 : (sp-40).toNat = sp.toNat-40 := subNat sp 40 (by omega)
  have off48 : (sp-48).toNat = sp.toNat-48 := subNat sp 48 (by omega)
  have off56 : (sp-56).toNat = sp.toNat-56 := subNat sp 56 (by omega)
  obtain ⟨a0,t0⟩ := op2095e0 o h (a := sp-8) (by rw [ps])
    (env.cell h (by unfold DonePC; decide) _ (by omega) (by omega))
  have a1 := op2095e1 o a0.dest
  obtain ⟨a2,t2⟩ := op2095e4 o a1.dest (a := sp-16) (by rw [a1.other 4 (by decide),pushPtr a0,BitVec.sub_sub]; rfl)
    (env.cell a1.dest (by unfold DonePC; decide) _ (by omega) (by omega))
  obtain ⟨a3,t3⟩ := op2095e6 o a2.dest (a := sp-24) (by rw [pushPtr a2,BitVec.sub_sub]; rfl)
    (env.cell a2.dest (by unfold DonePC; decide) _ (by omega) (by omega))
  obtain ⟨a4,t4⟩ := op2095e8 o a3.dest (a := sp-32) (by rw [pushPtr a3,BitVec.sub_sub]; rfl)
    (env.cell a3.dest (by unfold DonePC; decide) _ (by omega) (by omega))
  obtain ⟨a5,t5⟩ := op2095ea o a4.dest (a := sp-40) (by rw [pushPtr a4,BitVec.sub_sub]; rfl)
    (env.cell a4.dest (by unfold DonePC; decide) _ (by omega) (by omega))
  obtain ⟨a6,t6⟩ := op2095ec o a5.dest (a := sp-48) (by rw [pushPtr a5,BitVec.sub_sub]; rfl)
    (env.cell a5.dest (by unfold DonePC; decide) _ (by omega) (by omega))
  obtain ⟨a7,t7⟩ := op2095ed o a6.dest (a := sp-56) (by rw [pushPtr a6,BitVec.sub_sub]; rfl)
    (env.cell a6.dest (by unfold DonePC; decide) _ (by omega) (by omega))
  have a8 := op2095ee o a7.dest
  have bp : R r (k+9) 5 = sp-8 := by
    rw [a8.other 5 (by decide),pushRegs a7 5 (by decide),pushRegs a6 5 (by decide),pushRegs a5 5 (by decide),
      pushRegs a4 5 (by decide),pushRegs a3 5 (by decide),pushRegs a2 5 (by decide),a1.val,pushPtr a0]
  refine ⟨a8.dest,?_,⟨?_,bp,?_⟩⟩
  · apply ((((((((t0.afterStep a1.trace).join t2).join t3).join t4).join t5).join t6).join t7).afterStep a8.trace).allow
    intro x hx
    simp only [octets] at hx
    unfold StackPart; omega
  · rw [a8.other 4 (by decide),pushPtr a7]
  · rw [a8.val,pushRegs a7 7 (by decide),pushRegs a6 7 (by decide),pushRegs a5 7 (by decide),
      pushRegs a4 7 (by decide),pushRegs a3 7 (by decide),pushRegs a2 7 (by decide),
      a1.other 7 (by decide),pushRegs a0 7 (by decide),di]

private theorem beginPoll (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x2095f1)
    (room : Room sp) (s : Locals r k sp len) :
    Reached r (k+24) root 0x209610 ∧ Trace r k (k+24) (StackPart (sp-56)) ∧
    PollRegs r (k+24) sp len (clockValue r (k+4)) (D r k txHead 16) 999999 := by
  have a := op2095f1 o h
  have b := op2095f7 o a.dest rfl (env.live a.dest (by unfold DonePC; decide) _ _ (by unfold Region; decide))
    ((noLoad a.trace o _ _ (by decide)).trans (loadByte r k txHead))
  have d := op2095ff o b.dest
  have keep (j : BitVec 5) (h12 : j ≠ 12) (h13 : j ≠ 13) (h15 : j ≠ 15) : R r (k+3) j = R r k j := by
    rw [d.other j h13,b.other j h12,a.other j h15]
  have z := clockCall o env d.dest room ((keep 4 (by decide) (by decide) (by decide)).trans s.ptr)
    (ret := 0x20960a) op209605 (by unfold DonePC; decide) (by decide)
  have n := op20960a o z.dest
  have p := op20960d o n.dest
  have tr := ((((a.trace.trans b.trace).trans d.trace).beforeStep z.trace).afterStep n.trace).afterStep p.trace
  refine ⟨p.dest,tr,⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,scratchLoad o tr (by decide)⟩⟩
  · rw [p.regs 4,n.other 4 (by decide),z.stack,afterClock]
  · rw [p.regs 5,n.other 5 (by decide),z.saved.bp,keep 5 (by decide) (by decide) (by decide),s.bp]
  · rw [p.regs 3,n.other 3 (by decide),z.saved.bx,keep 3 (by decide) (by decide) (by decide),s.bx]
  · rw [p.regs 15,n.other 15 (by decide),z.saved.r15,d.other 15 (by decide),b.other 15 (by decide),a.val]
  · rw [p.regs 12,n.other 12 (by decide),z.saved.r12,d.other 12 (by decide),b.val]
  · rw [p.regs 14,n.val,z.val]
  · rw [p.regs 13,n.other 13 (by decide),z.saved.r13,d.val]; rfl

theorem txPoll (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x2095e0)
    (c : Caller r k sp ret) (di : R r k 7 = len) :
    ∃ l ok, Reached r l root (if ok then 0x209680 else 0x20965d) ∧
      Trace r k l (StackPart sp) ∧ Locals r l sp len ∧
      PollPath r (k+33) root (clockValue r (k+13)) (D r k txHead 16) 999999 ok := by
  have stackMin := stackFloor_min
  obtain ⟨a,pre,s⟩ := saveFrame o env h c.room c.ptr di
  obtain ⟨b,tb,sb⟩ := beginPoll o env a c.room s
  rw [scratchLoad o pre (by decide : txHead.toNat + 16/8 ≤ 0x1200000)] at sb
  obtain ⟨l,ok,z,path⟩ := pollLoop o env c.room b sb (by decide)
  have post := tb.trans z.tr
  have ⟨lo,_⟩ := c.room
  have off : (sp-56).toNat = sp.toNat-56 := subNat sp 56 (by omega)
  refine ⟨l,ok,z.dest,pre.trans (post.allow ?_),z.regs,path⟩
  intro x hx; unfold StackPart at *; omega

private theorem epilogue (o : Ordinary r) (env : Env r root)
    (h : Reached r k root 0x209671) (room : Room sp) (top : D r k sp 64 = ret)
    (low : ret.toNat < 2^32) (ptr : R r k 4 = sp-56) (ans : R r k 0 = w) :
    Returned r k (k+8) root sp ret w noneAt := by
  have stackMin := stackFloor_min
  have ⟨lo,hi⟩ := room
  have off8 : (sp-8).toNat = sp.toNat-8 := subNat sp 8 (by omega)
  have off16 : (sp-16).toNat = sp.toNat-16 := subNat sp 16 (by omega)
  have off24 : (sp-24).toNat = sp.toNat-24 := subNat sp 24 (by omega)
  have off32 : (sp-32).toNat = sp.toNat-32 := subNat sp 32 (by omega)
  have off40 : (sp-40).toNat = sp.toNat-40 := subNat sp 40 (by omega)
  have off48 : (sp-48).toNat = sp.toNat-48 := subNat sp 48 (by omega)
  have a0 := op209671 o h
  have ps1 : R r (k+1) 4 = sp-48 := by
    rw [a0.val,ptr,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  obtain ⟨a1,t1⟩ := op209675 o a0.dest ps1 (w := D r (k+1) (sp-48) 64)
    ⟨env.cell a0.dest (by unfold DonePC; decide) _ (by omega) (by omega),rfl⟩
  have ps2 : R r (k+2) 4 = sp-40 := by
    rw [popPtr a1,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  obtain ⟨a2,t2⟩ := op209676 o a1.dest ps2 (w := D r (k+2) (sp-40) 64)
    ⟨env.cell a1.dest (by unfold DonePC; decide) _ (by omega) (by omega),rfl⟩
  have ps3 : R r (k+3) 4 = sp-32 := by
    rw [popPtr a2,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  obtain ⟨a3,t3⟩ := op209678 o a2.dest ps3 (w := D r (k+3) (sp-32) 64)
    ⟨env.cell a2.dest (by unfold DonePC; decide) _ (by omega) (by omega),rfl⟩
  have ps4 : R r (k+4) 4 = sp-24 := by
    rw [popPtr a3,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  obtain ⟨a4,t4⟩ := op20967a o a3.dest ps4 (w := D r (k+4) (sp-24) 64)
    ⟨env.cell a3.dest (by unfold DonePC; decide) _ (by omega) (by omega),rfl⟩
  have ps5 : R r (k+5) 4 = sp-16 := by
    rw [popPtr a4,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  obtain ⟨a5,t5⟩ := op20967c o a4.dest ps5 (w := D r (k+5) (sp-16) 64)
    ⟨env.cell a4.dest (by unfold DonePC; decide) _ (by omega) (by omega),rfl⟩
  have ps6 : R r (k+6) 4 = sp-8 := by
    rw [popPtr a5,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  obtain ⟨a6,t6⟩ := op20967e o a5.dest ps6 (w := D r (k+6) (sp-8) 64)
    ⟨env.cell a5.dest (by unfold DonePC; decide) _ (by omega) (by omega),rfl⟩
  have pre := ((((((a0.trace.trans t1).trans t2).trans t3).trans t4).trans t5).trans t6)
  have z := op20967f o a6.dest (a6.ptr.trans (BitVec.sub_add_cancel sp 8))
    ⟨env.cell a6.dest (by unfold DonePC; decide) _ (by omega) hi,(noLoad pre o _ _ hi).trans top⟩ low
  refine ⟨z.dest,pre.trans z.trace,z.val,?_⟩
  rw [z.other 0 (by decide),popRegs a6 0 (by decide) (by decide),popRegs a5 0 (by decide) (by decide),
    popRegs a4 0 (by decide) (by decide),popRegs a3 0 (by decide) (by decide),popRegs a2 0 (by decide) (by decide),
    popRegs a1 0 (by decide) (by decide),a0.other 0 (by decide),ans]

def ReleaseMask (sp x : Word) := StackPart sp x ∨ fields txHead 2 x

theorem releaseAllowed (sp x : Word) (hx : ReleaseMask sp x) : CompletionMask sp x := by
  rcases hx with t|t
  · exact .inl t
  · right; left; unfold NicSys.Driver; simp [fields,txHead] at t; omega

def Released (r : KernelRun) (k l : Nat) (sp : Word) :=
  ∃ j, l = j+11 ∧ Trace r k j (StackPart sp) ∧
    StoreAt r j txHead (D r k txHead 16 + 1) ∧ Trace r (j+1) l noneAt

theorem releaseSlot (o : Ordinary r) (env : Env r root) (c : Caller r k sp ret)
    (h : Reached r l root 0x209680) (pre : Trace r k l (StackPart sp)) (s : Locals r l sp len) :
    Returned r k (l+11) root sp ret len (ReleaseMask sp) ∧
      Released r k (l+11) sp ∧ D r (l+11) txHead 16 = D r k txHead 16 + 1 := by
  have head : D r l txHead 16 = D r k txHead 16 := scratchLoad o pre (by decide)
  have dest := env.wr h (by unfold DonePC; decide) txHead 2 (by unfold Region txHead; decide)
  have d := op209680 o h rfl dest.toBacked head dest
  have e := op209687 o d.dest
  have f := op20966e o e.dest
  have tr : Trace r k (l+3) (ReleaseMask sp) :=
    ((pre.join d.trace).afterStep e.trace).afterStep f.trace
  have z := epilogue o env f.dest c.room (returnedTop o (tr.allow (releaseAllowed sp)) c)
    c.low (by rw [f.other 4 (by decide),e.regs 4,d.regs 4,s.ptr])
    (w := len) (by rw [f.val,e.regs 3,d.regs 3,s.bx])
  have tail := (e.trace.trans f.trace).trans z.trace
  exact ⟨(z.allow (fun _ h => False.elim h)).prepend tr,⟨l,rfl,pre,d.issue,tail⟩,
    (noLoad tail o _ _ (by decide)).trans (d.load (by decide) (by decide) (by decide))⟩

def FaultPath (r : KernelRun) (k l : Nat) (root sp : Word) :=
  ∃ a b, k ≤ a ∧ Reached r a root 0x209420 ∧ R r a 7 = 1 ∧
    Stopped r a b root (sp-64) 0x209667 ∧ Retired r a b root (sp-64) ∧ l = b+10

theorem faultExit (o : Ordinary r) (env : Env r root) (admin : AdminSubmitCb r root)
    (c : Caller r k sp ret) (h : Reached r l root 0x20965d)
    (pre : Trace r k l (StackPart sp)) (s : Locals r l sp len) :
    ∃ u, Returned r k u root sp ret ioErr (StopMask sp) ∧
      D r u online 32 = 0 ∧ Frozen r k u ∧ FaultPath r k u root sp := by
  have stackMin := stackFloor_min
  have ⟨lo,hi⟩ := c.room
  have off : (sp-64).toNat = sp.toNat-64 := subNat sp 64 (by omega)
  have a := op20965d o h
  obtain ⟨b,tb⟩ := op209662 o a.dest (a := sp-64) (by rw [a.other 4 (by decide),s.ptr,BitVec.sub_sub]; rfl)
    (env.cell a.dest (by unfold DonePC; decide) _ (by omega) (by omega))
  have one : R r (l+2) 7 = 1 := (pushRegs b 7 (by decide)).trans a.val
  obtain ⟨j,z,path⟩ := stop_device_fault o env admin b.dest
    (sp := sp-64) (ret := 0x209667) ⟨pushPtr b,b.top,⟨by omega,by omega⟩,by decide⟩ (by rw [one]; decide)
  have d := op209667 o z.out.dest
  have e := op20966e o d.dest
  have smaller : ∀ x, StopMask (sp-64) x → StopMask sp x := by
    intro x hx
    unfold StopMask StopRest DestroyMask StackPart at hx ⊢
    rcases hx with hx|((hx|hx)|hx)
    · exact .inl hx
    · exact .inr (.inl (.inl ⟨hx.1,by have := hx.2; omega⟩))
    · exact .inr (.inl (.inr hx))
    · exact .inr (.inr hx)
  have start : Trace r k (l+2) (StackPart sp) :=
    (pre.afterStep a.trace).trans (tb.allow (by unfold octets StackPart; omega))
  have tr : Trace r k (j+2) (StopMask sp) :=
    (((start.allow fun _ hx => .inr (.inl (.inl hx))).trans (z.out.trace.allow smaller)).afterStep d.trace).afterStep e.trace
  have back := epilogue o env e.dest c.room (returnedTop o (tr.allow (stopAllowed sp)) c) c.low
    (by rw [e.other 4 (by decide),d.other 4 (by decide),z.out.stack,afterClock]) (e.val.trans d.val)
  have endTr := tr.afterStep back.trace
  refine ⟨_,(back.allow (fun _ h => False.elim h)).prepend tr,
    (noLoad ((d.trace.trans e.trace).trans back.trace) o _ _ (by decide)).trans z.down,
    frozenOf o endTr (stopApart sp),l+2,j,start.order,b.dest,one,z,path,rfl⟩

def Polled (r : KernelRun) (k : Nat) (root : Word) (ok : Bool) :=
  PollPath r (k+33) root (clockValue r (k+13)) (D r k txHead 16) 999999 ok

def Outcome (r : KernelRun) (k l : Nat) (root sp len : Word) :=
  (Polled r k root true ∧ R r l 0 = len ∧ Released r k l sp ∧
    D r l txHead 16 = D r k txHead 16 + 1 ∧ Trace r k l (ReleaseMask sp)) ∨
  (Polled r k root false ∧ R r l 0 = ioErr ∧ D r l online 32 = 0 ∧
    Frozen r k l ∧ FaultPath r k l root sp ∧ Trace r k l (StopMask sp))

theorem complete_tx (o : Ordinary r) (env : Env r root) (admin : AdminSubmitCb r root)
    (h : Reached r k root 0x2095e0) (c : Caller r k sp ret) (di : R r k 7 = len) :
    ∃ l, Returned r k l root sp ret (R r l 0) (CompletionMask sp) ∧ Outcome r k l root sp len := by
  obtain ⟨j,ok,b,tr,s,path⟩ := txPoll o env h c di
  cases ok with
  | true =>
    obtain ⟨z,free,inc⟩ := releaseSlot o env c b tr s
    exact ⟨_,⟨z.dest,z.trace.allow (releaseAllowed sp),z.stack,rfl⟩,
      .inl ⟨path,z.val,free,inc,z.trace⟩⟩
  | false =>
    obtain ⟨l,z,down,fr,st⟩ := faultExit o env admin c b tr s
    exact ⟨l,⟨z.dest,z.trace.allow (stopAllowed sp),z.stack,rfl⟩,
      .inr ⟨path,z.val,down,fr,st,z.trace⟩⟩

theorem Outcome.result (out : Outcome r k l root sp len) :
    R r l 0 = len ∨ R r l 0 = ioErr :=
  out.imp (fun t => t.2.1) (fun t => t.2.1)

theorem Outcome.noReuse (o : Ordinary r) (out : Outcome r k l root sp len)
    (size : len.toNat ≤ 1514) (err : R r l 0 = ioErr) :
    D r l online 32 = 0 ∧ ∀ j, k ≤ j → j ≤ l →
      D r j txTail 16 = D r k txTail 16 ∧ D r j txHead 16 = D r k txHead 16 ∧
      D r j 0x62a988 64 = D r k 0x62a988 64 ∧ D r j 0x62a990 64 = D r k 0x62a990 64 := by
  rcases out with t|⟨_,_,down,fr,_,tr⟩
  · rw [←t.2.1,err] at size
    exact False.elim ((by decide : ¬ioErr.toNat ≤ 1514) size)
  refine ⟨down,?_⟩
  intro j lo hi
  have tj : Trace r k j (CompletionMask sp) :=
    ⟨lo,fun i a b => (tr.allow (stopAllowed sp)).cpu i a (by omega)⟩
  obtain ⟨head,tail⟩ := fr j lo hi
  refine ⟨tail,head,tj.load o _ _ (by decide) ?_,tj.load o _ _ (by decide) ?_⟩
  all_goals simp [CompletionMask,fields,StackPart,NicSys.Driver,Dma,Mmio]; omega

theorem completeTxCb (o : Ordinary r) (env : Env r root) (admin : AdminSubmitCb r root) :
    NicSys.CompleteTxCb r root := by
  constructor
  intro k sp ret len h c di _ _
  obtain ⟨l,z,out⟩ := complete_tx o env admin h c di
  exact ⟨l,z,out.result⟩

def SameJournals (r : KernelRun) (k l : Nat) :=
  ∀ b i j : Nat, b+i = k → b+j = l → Frames r b i →
    Frames r b j ∧ ∀ t, i ≤ t → t ≤ j → ∀ d : Harness.Pipe,
      record r b t d = record r b i d ∧
      ∀ n, (Pipes.current r b t d).index n = (Pipes.current r b i d).index n

theorem completeTx_preserves_confinement (o : Ordinary r) (env : Env r root)
    (admin : AdminSubmitCb r root) (h : Reached r k root 0x2095e0) (c : Caller r k sp ret)
    (di : R r k 7 = len) :
    ∃ l, Returned r k l root sp ret (R r l 0) (CompletionMask sp) ∧
      Outcome r k l root sp len ∧ Confinement r k l ∧ SameJournals r k l ∧
      ∀ j, k ≤ j → j ≤ l → Confinement r k j := by
  obtain ⟨l,z,out⟩ := complete_tx o env admin h c di
  have cf := safeTables o z.trace
  refine ⟨l,z,out,cf,fun _ _ _ a b init => cf.pipeRecords a b init,?_⟩
  intro j lo hi
  exact safeTables o (sp := sp) ⟨lo,fun i a b => z.trace.cpu i a (by omega)⟩

private theorem noEarlier {i j : Nat} (beforeLast : i < j) (bound : j ≤ fuel)
    (prev : ∀ t, t < j → Retry r (k+32*t) root start hd)
    (last : (MatchPhase r (k+32*i) hd ∧ (ok = true ↔ ValidFields r (k+32*i+6) hd)) ∨
      (¬MatchPhase r (k+32*i) hd ∧ ok = false ∧
       (10000000 ≤ Elapsed r (k+32*i+6) start ∨ i = fuel))) : False := by
  obtain ⟨_,miss,short⟩ := prev i beforeLast
  rcases last with t|t
  · exact miss t.1
  · have := t.2.2
    omega

theorem PollPath.unique {other : Bool} (a : PollPath r k root start hd fuel ok)
    (b : PollPath r k root start hd fuel other) : ok = other := by
  obtain ⟨i,hi,pi,_,ti⟩ := a
  obtain ⟨j,hj,pj,_,tj⟩ := b
  have eq : i = j := by
    have le : ¬i < j := fun lt => noEarlier lt hj pj ti
    have ge : ¬j < i := fun lt => noEarlier lt hi pi tj
    omega
  subst j
  rcases ti with x|x <;> rcases tj with y|y
  · exact Bool.eq_iff_iff.mpr (x.2.trans y.2.symm)
  · exact False.elim (y.1 x.1)
  · exact False.elim (x.1 y.1)
  · exact x.2.1.trans y.2.1.symm

theorem Outcome.onMetal (out : Outcome r k l root sp len) (path : Polled r k root ok) :
    if ok then
      R r l 0 = len ∧ Released r k l sp ∧ D r l txHead 16 = D r k txHead 16 + 1
    else
      R r l 0 = ioErr ∧ D r l online 32 = 0 ∧ Frozen r k l ∧ FaultPath r k l root sp := by
  rcases out with ⟨p,ax,free,head,_⟩|⟨p,ax,off,fr,call,_⟩
  · rw [PollPath.unique path p]
    exact ⟨ax,free,head⟩
  · rw [PollPath.unique path p]
    exact ⟨ax,off,fr,call⟩

theorem Outcome.buffers (out : Outcome r k l root sp len) (c : Caller r k sp ret) :
    KeepsTxBuffers r k l := by
  have stackMin := stackFloor_min
  apply txBuffers c.room.2
  rcases out with ⟨_,_,_,_,tr⟩|⟨_,_,_,_,_,tr⟩
  · apply tr.allow
    intro x hx
    rcases hx with s|w
    · exact .inl (.inr (.inl (.inl s)))
    · right; unfold NicSys.Driver; simp [fields,txHead] at w; omega
  · exact tr.allow fun _ h => .inl h

theorem Outcome.tail (o : Ordinary r) (out : Outcome r k l root sp len) :
    ∀ j, k ≤ j → j ≤ l → D r j txTail 16 = D r k txTail 16 := by
  intro j lo hi
  rcases out with ⟨_,_,_,_,tr⟩|⟨_,_,_,fr,_,_⟩
  · have tj : Trace r k j (ReleaseMask sp) := ⟨lo,fun i a b => tr.cpu i a (Nat.lt_of_lt_of_le b hi)⟩
    refine tj.load o _ _ (by decide) ?_
    simp [fields,txTail,ReleaseMask,StackPart,txHead]
    omega
  · exact (fr j lo hi).2

end JobChannel.HTTPS.Agent.Low.NicDone
