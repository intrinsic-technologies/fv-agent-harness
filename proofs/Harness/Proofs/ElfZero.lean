import Harness.Proofs.ElfOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.ElfExec
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Sched (R D M field area Trail Slot)
open _root_.JobChannel.HTTPS.Agent.Low.Channel
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add)

variable {root ret sp p q a x w : Word} {r : KernelRun} {k l u n : Nat} {s : Slot}

open _root_.JobChannel.HTTPS.Agent.Low.Direct (virtualAt stackBelow)
open Transfer (userByte homeOf userAt)
open Startup.Window (Span Present)
variable {m m' : Ram} {src dst buf hub off info : Word} {i j t depth : Nat}
variable {A B : Nat → Prop} {P : Word → Prop}

open X86Proofs.CFG X86Proofs.Lift
open _root_.JobChannel.HTTPS.Agent.Low.Direct (output outputAddr Upper Enabled Mapped mov8_step directOffset)
variable {pa v : Word}

theorem addrHigh (h : dst.toNat + n ≤ 2^38) (lt : i < n) :
    (dst + num i).toNat = dst.toNat + i := by
  rw [BitVec.toNat_add,Transfer.wordNat (by omega),Nat.mod_eq_of_lt (by omega)]

theorem zeroStoreOp [Bindings] {s : Cpu} {C : Prop} (h : At root s 0x206f00 C) (map : Enabled root s)
    (ok : Upper s.external.ram pa) (addr : output s = pa + directOffset) :
    X86.Machine.step s = some (.next (X86Proofs.afterStep s 4 fun t =>
      {withNextIP (dataAccess t "store") (BitVec.add s.RIP 4#64) with
        external := memStore t.external pa ((reg s 6).setWidth 8)})) := by
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  have link : Slice 0x206f00 [0x40,0x88,0x34,0x08] := (by constructor; decide; decide; kernel_rfl)
  have seen := (link.fetch (s := s) h.code).bytesAt
  rw [←h.pc] at seen
  refine mov8_step h.ready map [0x40]
    (by intro q hq; simp only [List.mem_singleton] at hq; subst q; exact .inl (by unfold RexPrefix; decide))
    (by decide) rfl rfl rfl 6 (.sib 0 (some 1) 0 .none) (by decide)
    ⟨(fun h => by contradiction),rfl,rfl,rfl,rfl,rfl⟩ (.inl rfl) ⟨h.ready.dsCode,h.ready.dsData⟩
    seen (by rw [h.pc]; decide) ?_
  exact ok.span ((outputAddr s (BitVec.add s.RIP 4#64)).trans addr)

theorem zeroHighStore (h : Reached r k root 0x206f00) (map : Direct.Mapped r k root)
    (ok : Upper (r.state k).cpu.external pa) (addr : output (stage r k) = pa + directOffset) :
    ∃ t, @Store (binding r k) root (stage r k) t 0x206f04 pa 8 ((reg (stage r k) 6).setWidth 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  rw [←stage_ram] at ok
  let s := stage r k
  let byte := (reg s 6).setWidth 8
  let next := BitVec.add s.RIP 4#64
  let t := X86Proofs.afterStep s 4 fun t =>
    {withNextIP (dataAccess t "store") next with external := memStore t.external pa byte}
  have fix : fixedPart t = fixedPart s := fixedPart_afterStep_store s 4 pa byte next
  refine ⟨t,⟨⟨zeroStoreOp h map ok addr,h.ready.afterStore byte ok.safe fix rfl,
    (afterStep_store_rip h.ready.toReady 4 pa byte next).trans
      (by unfold next s; rw [h.pc]; rfl),rfl,store_ram _ _ _,ok.silent _,fix⟩,?_⟩⟩
  intro j
  exact (AgreesExcept.afterStep_store s 4 pa byte next).agree (.reg j) (by simp) rfl

structure Clearable (m : Ram) (dst : Word) (n : Nat) : Prop where
  lo : 2^32 ≤ dst.toNat
  hi : dst.toNat+n ≤ 2^38
  live : ∀ j < n, (m[dst+num j]?).isSome

theorem Clearable.flow {n : Nat} (a : Clearable (r.state k).cpu.external dst n) (f : Flow r k l P) :
    Clearable (r.state l).cpu.external dst n :=
  ⟨a.lo,a.hi,fun j hj => f.live _ (.inr (.inr (by have := a.lo; rw [addrHigh a.hi hj]; omega))) (a.live j hj)⟩

private def ClearRange (dst : Word) (i n : Nat) (x : Word) :=
  dst.toNat + i ≤ x.toNat ∧ x.toNat < dst.toNat+n

private structure Cleared (r : KernelRun) (k l : Nat) (root dst : Word) (i n : Nat) : Prop where
  dest : Reached r l root 0x206f0c
  keep : ∀ j, j ≠ 1 → reg (stage r l) j = reg (stage r k) j
  flow : Flow r k l (ClearRange dst i n)
  zero : ∀ j, i ≤ j → j < n → (r.state l).cpu.external[dst+num j]? = some 0

private theorem clearLoop {n i : Nat} (o : Ordinary r)
    (budget : Nat) (enough : n ≤ i+budget) (lt : i < n)
    (h : Reached r k root 0x206f00) (map : Direct.Mapped r k root) (area : Clearable (r.state k).cpu.external dst n)
    (base : reg (stage r k) 0 = dst + directOffset) (idx : reg (stage r k) 1 = num i)
    (count : reg (stage r k) 2 = num n) (zero : (reg (stage r k) 6).setWidth 8 = 0) :
    ∃ l, Cleared r k l root dst i n := by
  induction budget generalizing i k with
  | zero => omega
  | succ budget ih =>
    have hi := area.hi
    have low := area.lo
    have loc := addrHigh hi lt
    have up : Direct.Upper (M r k) (dst+num i) := ⟨by omega,by omega,area.live i lt⟩
    obtain ⟨t,st0⟩ := zeroHighStore h map up (by
      rw [Direct.output,base,idx,BitVec.add_assoc,BitVec.add_comm directOffset,BitVec.add_assoc])
    letI := binding r k
    have eff : EffectAt r k root t 0x206f04 (dst+num i) ((reg (stage r k) 6).setWidth 8) := st0.toWriteEdge
    have res := eff.processor o.booted
    have a := quietResult.atNext res o st0.ready st0.pc h.covered
    have regs (j : BitVec 5) : reg (stage r (k+1)) j = reg (stage r k) j := by
      rw [quietResult.next res o]; exact st0.regs j
    have storeFl : Flow r k (k+1) (ClearRange dst i n) :=
      (storeFlow o h.covered eff (.inr ⟨up.lo,up.hi⟩)).allow (by
        intro x hx; subst x; unfold ClearRange; omega)
    have atByte : (r.state (k+1)).cpu.external[dst+num i]? = some 0 := by
      rw [physicalByte o.booted h.covered eff _ (.inr (.inr up.lo)),zero]
      have eq := memStore_getElem?_self (r.state k).cpu.external (dst+num i) (0#8)
        (by decide) 0 (by decide)
      rw [show BitVec.ofNat 64 0 = 0 from rfl] at eq
      rw [show storedByte (0#8) 0 = 0 by decide] at eq
      simpa using eq
    have b : Changed r (k+1) root 0x206f07 1 (reg (stage r (k+1)) 1+1) :=
      inc64Step o a 0x48 0xc1 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
    have inc : reg (stage r (k+2)) 1 = num (i+1) := by
      rw [b.val,regs,idx]; exact num_add i 1
    obtain ⟨c,fl⟩ := cmp64RRStep o b.dest 0x48 0xca (by decide) rfl
      (by constructor; decide; decide; kernel_rfl)
    have more : cc (stage r (k+3)) 5 = decide (i+1 < n) := by
      rw [cc,fl,condHolds_5,cmpSpec_ZF]
      change (!(reg (stage r (k+2)) 2 == reg (stage r (k+2)) 1)) = _
      rw [b.other 2 (by decide),regs,count,inc,Bool.eq_iff_iff,Bool.not_eq_true',
        beq_eq_false_iff_ne,decide_eq_true_eq]
      constructor
      · intro ne; have diff : n ≠ i+1 := fun eq => ne (congrArg num eq); omega
      · intro small eq
        have := congrArg BitVec.toNat eq
        simp only [num,BitVec.toNat_ofNat] at this
        omega
    have d := cond8 o c.dest 5 0xf4 _ more (by constructor; decide; decide; kernel_rfl) (by decide)
    have st := (b.still.trans c.still).trans d.still
    have flow := storeFl.trans (.plain st)
    have kept (j : BitVec 5) (j1 : j ≠ 1) : reg (stage r (k+4)) j = reg (stage r k) j := by
      rw [d.regs,c.regs,b.other j j1,regs]
    have head : (r.state (k+4)).cpu.external[dst+num i]? = some 0 :=
      (st.high.ram _ (.inr up.lo)).trans atByte
    by_cases next : i+1 < n
    · rw [decide_eq_true next] at d
      obtain ⟨l,res⟩ := ih (i:=i+1) (by omega) next d.dest
        (flow.mapped map (by
          intro x hx h
          have : x.toNat < 0x21a00000 := hx.2
          have := h.1; omega)) (area.flow flow)
        ((kept 0 (by decide)).trans base) (by rw [d.regs,c.regs,inc])
        ((kept 2 (by decide)).trans count) (by rw [kept 6 (by decide),zero])
      refine ⟨l,res.dest,fun j j1 => (res.keep j j1).trans (kept j j1),
        flow.trans (res.flow.allow fun x hx => ⟨Nat.le_trans (by omega) hx.1,hx.2⟩),?_⟩
      intro j ge top
      by_cases same : i = j
      · subst j
        exact (res.flow.frame _ (.inr (.inr up.lo)) (fun bad => by have := bad.1; omega)).trans head
      exact res.zero j (by omega) top
    · rw [decide_eq_false next] at d
      exact ⟨k+4,d.dest,kept,flow,fun j ge top => by rw [show j=i by omega]; exact head⟩

private theorem afterClear (f : Flow r k l (RangeMask dst n))
    (c : Contains (r.state k).cpu.external a v) 
    (away : 2^32 ≤ dst.toNat) : Contains (r.state l).cpu.external a v := by
  have := c.hi
  have := c.lo
  refine ⟨f.cell c.toCell,(flowMemLoadEq f a 64 (by omega) ?_).trans c.value⟩
  intro j hj hx
  have := Pipes.small_add (a:=a) (i:=j) (by omega)
  unfold RangeMask at hx
  omega

theorem zeroBSS (o : Ordinary r) (h : Entering r k root 0x206ef0 ret 1)
    (map : Direct.Mapped r k root) (area : Clearable (r.state k).cpu.external dst n) (pos : 0 < n)
    (di : reg (stage r k) 7 = dst + directOffset) (zero : (reg (stage r k) 6).setWidth 8 = 0)
    (count : reg (stage r k) 2 = num n) :
    ∃ t, SyscallResult r k t root ret (reg (stage r k) 4) (dst + directOffset)
      (fun x => StackPart (reg (stage r k) 4) x ∨ RangeMask dst n x) ∧
      ∀ j < n, (r.state t).cpu.external[dst+num j]? = some 0 := by
  have a := push o h.dest rfl h.stack.free.fst 0x55 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have front := pushFlow a (Nat.le_refl _)
  have b : Changed r (k+1) root 0x206ef4 5 (reg (stage r (k+1)) 4) :=
    mov64RRStep o a.dest 0x48 0xe5 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have c : Changed r (k+2) root 0x206ef7 0 (reg (stage r (k+2)) 7) :=
    mov64RRStep o b.dest 0x48 0xf8 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨d,z,_⟩ := test64SelfStep o c.dest 0x48 0xd2 (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
  have hi := area.hi
  have nz : num n ≠ 0 := by
    intro eq
    have eq' := congrArg BitVec.toNat eq
    rw [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at eq'
    exact Nat.ne_of_gt pos eq'
  change cc _ 4 = decide (reg (stage r (k+3)) 2 = 0) at z
  rw [c.other 2 (by decide),b.other 2 (by decide),a.regs 2 (by decide),count,decide_eq_false nz] at z
  have e := cond8 o d.dest 4 0x10 _ z (by constructor; decide; decide; kernel_rfl) (by decide)
  have f : Changed r (k+5) root 0x206efe 1 0 :=
    xor32SelfStep o e.dest 0xc9 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have g := Transfer.alignBytes o f.dest (by constructor; decide; decide; kernel_rfl)
  have pre := ((((b.still.trans c.still).trans d.still).trans e.still).trans f.still).trans g.still
  have keep (j : BitVec 5) (j0 : j ≠ 0) (j1 : j ≠ 1) (j5 : j ≠ 5) :
      reg (stage r (k+7)) j = reg (stage r (k+1)) j := by
    rw [g.regs,f.other j j1,e.regs,d.regs,c.other j j0,b.other j j5]
  have ax : reg (stage r (k+7)) 0 = dst + directOffset := by
    rw [g.regs,f.other 0 (by decide),e.regs,d.regs,c.val,b.other 7 (by decide),a.regs 7 (by decide),di]
  obtain ⟨l,loop⟩ := clearLoop (i:=0) o n (by omega) pos g.dest (map.keep (pre.high.trans a.high))
    (area.flow (front.trans (.plain pre))) ax (by rw [g.regs,f.val]; rfl)
    (by rw [keep 2 (by decide) (by decide) (by decide),a.regs 2 (by decide),count])
    (by rw [keep 6 (by decide) (by decide) (by decide),a.regs 6 (by decide),zero])
  have body : Flow r (k+1) l (RangeMask dst n) := (Flow.plain pre).trans loop.flow
  have ws := (h.stack.push a).words
  rw [a.ptr] at ws
  have ptr : reg (stage r l) 4 = reg (stage r k) 4-8 := by
    rw [loop.keep 4 (by decide),keep 4 (by decide) (by decide) (by decide),a.ptr]
  have pop0 := pop o loop.dest ptr (afterClear body ws.first area.lo)
    0x5d (by unfold PopOpcode; decide) (by decide) (by constructor; decide; decide; kernel_rfl)
  have rr := ws.rest.first
  rw [BitVec.sub_add_cancel] at rr
  have pop1 := leave o pop0.dest (pop0.ptr.trans (BitVec.sub_add_cancel _ _))
    ((afterClear body rr area.lo).move pop0.below) h.low (by constructor; decide; decide; kernel_rfl)
  have ep := pop0.still.trans pop1.still
  refine ⟨l+2,⟨pop1.dest,pop1.val,?_,?_,(front.join body).trans (.plain ep)⟩,?_⟩
  · rw [pop1.other 0 (by decide),pop0.regs 0 (by decide) (by decide),loop.keep 0 (by decide),ax]
  · intro j cj j4
    rw [pop1.other j j4]
    by_cases j5 : j = 5
    · subst j; exact pop0.val
    have js : j ≠ 0 ∧ j ≠ 1 := by
      rw [callee_saved_mem] at cj
      rcases cj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [pop0.regs j j5 j4,loop.keep j js.2,keep j js.1 js.2 j5,a.regs j j4]
  · intro j hj
    have loc := addrHigh hi hj
    have := area.lo
    exact (ep.high.ram _ (.inr (by omega))).trans (loop.zero j (Nat.zero_le _) hj)

end JobChannel.HTTPS.Agent.Low.ElfExec
