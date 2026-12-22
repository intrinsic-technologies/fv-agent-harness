import Harness.Proofs.CopyConcat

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

variable {root a x : Word} {n i k : Nat} {r : KernelRun}
namespace Direct
open X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open Pipes Loop Transfer
variable {mem : Ram} {l u cut : Nat} {P Q : Word → Prop}
variable {src dst : Nat → Word} {len : Nat} {sp ret : Word}

def StatusSource (x : Word) := 0x1200000 ≤ x.toNat ∧ x.toNat < 0x1600000

private theorem StatusSource.protectedByte (h : StatusSource x) : Protected x := .inl h.2

private theorem statusLoad (o : Ordinary r) (h : Reached r k root 0x206e70)
    (place : StatusSource x) (eq : input (stage r k) = virtualAt x)
    (live : ((r.state k).cpu.external[x]?).isSome) :
    Changed r k root 0x206e74 7 ((memLoad (r.state k).cpu.external x 8).setWidth 64) := by
  have := place.1
  have := place.2
  rw [virtualAt,ite_eq_left (by omega)] at eq
  rw [←stage_ram] at live ⊢
  have rd : Backed (stage r k).external.ram x 1 :=
    ⟨by omega,by unfold ceiling; omega,fun j hj => by simpa [show j = 0 by omega] using live⟩
  rw [←Backed.load (n := 8) rd]
  exact lowLoad o h eq rd

private theorem statusPair (o : Ordinary r) (h : Reached r k root 0x206e70)
    (map : Mapped r k root) (src : StatusSource a) (dst : Place x)
    (ia : input (stage r k) = virtualAt a) (oa : output (stage r k) = virtualAt x)
    (read : ((r.state k).cpu.external[a]?).isSome)
    (write : ((r.state k).cpu.external[x]?).isSome) : Pair r k root a x := by
  have load := statusLoad o h src ia read
  have transit : Flow r k (k+1) (fun y => y = x) := Flow.plain load.still
  have out : output (stage r (k+1)) = virtualAt x := by
    unfold output
    rw [load.other 0 (by decide),load.other 1 (by decide)]
    exact oa
  obtain ⟨cpu,store⟩ := writeOutput load.dest (map.keep load.high) dst out
    (transit.live _ dst.protectedByte write)
  letI := binding r (k+1)
  let v := (reg (stage r (k+1)) 7).setWidth 8
  have eff : EffectAt r (k+1) root cpu 0x206e78 x v := store.toWriteEdge
  have step : quietResult r (k+1) cpu := eff.processor o.booted
  refine ⟨step.atNext o store.ready store.pc load.dest.covered,transit.trans (storeFlow o load.dest.covered eff dst),?_,?_⟩
  · intro j ne
    rw [show k+2 = k+1+1 by rfl,step.next o]
    exact (store.regs j).trans (load.other j ne)
  · have self := memStore_getElem?_self_of_le (r.state (k+1)).cpu.external x v
      (by decide) 0 (by decide)
    rw [show x + BitVec.ofNat 64 0 = x by simp] at self
    refine (physicalByte o.booted load.dest.covered eff x dst.protectedByte).trans (self.trans ?_)
    rw [(by decide +kernel : ∀ x : BitVec 8, storedByte x 0 = UInt8.ofBitVec x) v]
    unfold v
    rw [load.val,truncate8,memLoad_8]
    change some (((r.state k).cpu.external[a]?).getD 0) = _
    obtain ⟨byte,eq⟩ := Option.isSome_iff_exists.mp read
    rw [eq,Option.getD_some]

structure StatusRange (m : Ram) (src : Nat → Word) (len : Nat) : Prop where
  place : ∀ i < len, StatusSource (src i)
  present : ∀ i < len, (m[src i]?).isSome
  linear : ∀ i < len, virtualAt (src 0) + num i = virtualAt (src i)

structure StatusBatch (m : Ram) (src dst : Nat → Word) (len : Nat) : Prop where
  source : StatusRange m src len
  target : Range m dst len
  separate : ∀ i < len, ∀ j < len, src i ≠ dst j
  unique : ∀ i < len, ∀ j < len, dst i = dst j → i = j

private theorem StatusRange.grow (a : StatusRange (r.state k).cpu.external src len) (h : Flow r k l P) :
    StatusRange (r.state l).cpu.external src len :=
  ⟨a.place,fun j lt => h.live _ (a.place j lt).protectedByte (a.present j lt),a.linear⟩

theorem StatusBatch.grow (a : StatusBatch (r.state k).cpu.external src dst len) (h : Flow r k l P) :
    StatusBatch (r.state l).cpu.external src dst len :=
  ⟨a.source.grow h,a.target.grow h,a.separate,a.unique⟩

private theorem statusByteStep (o : Ordinary r) (h : Reached r k root 0x206e70) (map : Mapped r k root)
    (batch : StatusBatch (r.state k).cpu.external src dst len)
    (ax : reg (stage r k) 0 = virtualAt (dst 0)) (si : reg (stage r k) 6 = virtualAt (src 0))
    (cx : reg (stage r k) 1 = num i) (dx : reg (stage r k) 2 = num len)
    (lt : i < len) (cap : len ≤ 4096) :
    Progress r k (k+5) root (i+1) len ∧ Flow r k (k+5) (fun x => x = dst i) ∧
      (r.state (k+5)).cpu.external[dst i]? = (r.state k).cpu.external[src i]? := by
  have a := statusPair o h map (batch.source.place i lt) (batch.target.place i lt)
    (by rw [input,si,cx,batch.source.linear i lt])
    (by rw [output,ax,cx,batch.target.linear i lt])
    (batch.source.present i lt) (batch.target.present i lt)
  have d := op6e78 o a.dest (by constructor; decide; decide; kernel_rfl)
  obtain ⟨e,fl⟩ := op6e7b o d.dest (by constructor; decide; decide; kernel_rfl)
  have next : reg (stage r (k+3)) 1 = num (i+1) := by
    rw [d.val,a.regs 1 (by decide),cx,num_inc]
  have go : cc (stage r (k+4)) 5 = decide (i+1 < len) := by
    rw [cc,fl,cmpNe,next,d.other 2 (by decide),a.regs 2 (by decide),dx,
      num_small (by omega),num_small (by omega),Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    omega
  have f := Loop.branch (p := 0x206e7e) o e.dest 0xf0 _ go (by constructor; decide; decide; kernel_rfl) (by decide)
  have rest : Flow r (k+2) (k+5) (fun _ => False) :=
    Flow.plain (d.still.trans (e.still.trans f.still))
  refine ⟨⟨?_,?_,?_⟩,a.flow.trans (rest.allow fun _ => False.elim),?_⟩
  · simpa only [loopPc,decide_eq_true_eq] using
      (show Reached r (k+5) root (if decide (i+1 < len) then 0x206e70 else 0x206e80) from f.dest)
  · rw [f.regs,e.regs,next]
  · intro j n1 n7
    rw [f.regs,e.regs,d.other j n1,a.regs j n7]
  · exact (rest.frame _ (batch.target.place i lt).protectedByte id).trans a.copied

structure StatusMoved (r : KernelRun) (k l : Nat) (src dst : Nat → Word) (n : Nat)
    (P : Word → Prop) : Prop where
  flow : Flow r k l (fun x => P x ∨ Seen dst n x)
  copied : ∀ j < n, ¬ P (src j) → (r.state l).cpu.external[dst j]? = (r.state k).cpu.external[src j]?

private theorem StatusRange.take (a : StatusRange mem src len) (le : i ≤ len) : StatusRange mem src i :=
  ⟨fun j hj => a.place j (by omega),fun j hj => a.present j (by omega),
    fun j hj => a.linear j (by omega)⟩

theorem StatusBatch.take (a : StatusBatch mem src dst len) (le : i ≤ len) : StatusBatch mem src dst i :=
  ⟨a.source.take le,a.target.take le,fun i hi j hj => a.separate i (by omega) j (by omega),
    fun i hi j hj => a.unique i (by omega) j (by omega)⟩

theorem StatusMoved.mapped (a : StatusMoved r k l src dst len P)
    (batch : StatusBatch (r.state k).cpu.external src dst len)
    (map : Mapped r k root) (sep : ∀ x, TableBytes c6iMetalLayout x → ¬ P x) :
    Mapped r l root := by
  apply a.flow.mapped map
  intro x hit hx
  rcases hx with left | ⟨j,hj,rfl⟩
  · exact sep x hit left
  · exact (batch.target.place j hj).noTable hit

private theorem StatusMoved.advance (a : StatusMoved r k l src dst i (fun _ => False))
    (batch : StatusBatch (r.state k).cpu.external src dst len) (lt : i < len)
    (step : Flow r l u (fun x => x = dst i))
    (new : (r.state u).cpu.external[dst i]? = (r.state l).cpu.external[src i]?) :
    StatusMoved r k u src dst (i+1) (fun _ => False) := by
  refine ⟨(a.flow.join step).allow ?_,?_⟩
  · intro x hx
    right
    rcases hx with (bad | ⟨j,hj,hx⟩) | hx
    · contradiction
    · exact ⟨j,by omega,hx⟩
    · exact ⟨i,by omega,hx⟩
  · intro j hj _
    by_cases eq : j = i
    · subst j
      refine new.trans (a.flow.frame _ (batch.source.place i lt).protectedByte ?_)
      rintro (bad | ⟨q,hq,eq⟩)
      · contradiction
      exact batch.separate i lt q (by omega) eq
    · refine (step.frame _ (batch.target.place j (by omega)).protectedByte ?_).trans
        (a.copied j (by omega) id)
      exact fun hit => eq (batch.unique j (by omega) i lt hit)

private theorem statusByteLoop (o : Ordinary r) (h : Reached r k root 0x206e70) (map : Mapped r k root)
    (batch : StatusBatch (r.state k).cpu.external src dst len)
    (ax : reg (stage r k) 0 = virtualAt (dst 0)) (si : reg (stage r k) 6 = virtualAt (src 0))
    (cx : reg (stage r k) 1 = 0) (dx : reg (stage r k) 2 = num len)
    (pos : 0 < len) (cap : len ≤ 4096) (hi : i ≤ len) :
    Progress r k (k+5*i) root i len ∧ StatusMoved r k (k+5*i) src dst i (fun _ => False) := by
  induction i with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact ⟨⟨by simpa only [loopPc,pos,↓reduceIte] using h,cx,fun _ _ _ => rfl⟩,
      .refl,fun j hj => by omega⟩
  | succ i ih =>
    have lt : i < len := hi
    obtain ⟨run,prev⟩ := ih (by omega)
    have here := run.dest
    simp only [loopPc,lt,↓reduceIte] at here
    obtain ⟨next,step,done⟩ := statusByteStep o here
      (prev.mapped (batch.take (by omega)) map (fun _ _ => id)) (batch.grow prev.flow)
      ((run.regs 0 (by decide) (by decide)).trans ax)
      ((run.regs 6 (by decide) (by decide)).trans si) run.val
      ((run.regs 2 (by decide) (by decide)).trans dx) lt cap
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ⟨⟨next.dest,next.val,fun j n1 n7 =>
      (next.regs j n1 n7).trans (run.regs j n1 n7)⟩,prev.advance batch lt step done⟩

theorem StatusMoved.above (a : StatusMoved r k l src dst len (StackPart sp))
    (b : StatusBatch (r.state k).cpu.external src dst len)
    (lo : 0x1200000 ≤ sp.toNat) :
    Above (r.state l).cpu.external (r.state k).cpu.external sp := by
  intro x hx top
  apply a.flow.frame x (.inl top)
  exact fun bad => bad.elim (fun h => Nat.not_lt_of_ge hx h.2)
    (b.target.away (by omega) top)

private theorem StatusMoved.only (a : StatusMoved r k l src dst len (fun _ => False))
    (b : StatusBatch (r.state k).cpu.external src dst len)
    (lo : 0x1200000 ≤ sp.toNat) :
    Above (r.state l).cpu.external (r.state k).cpu.external sp := by
  intro x hx top
  apply a.flow.frame x (.inl top)
  exact fun bad => bad.elim id (b.target.away (by omega) top)

theorem StatusMoved.weaken (a : StatusMoved r k l src dst len P) (inc : ∀ x, P x → Q x) :
    StatusMoved r k l src dst len Q :=
  ⟨a.flow.allow fun x h => h.imp_left (inc x),fun j lt off => a.copied j lt (off ∘ inc _)⟩

theorem StatusMoved.before (a : StatusMoved r l u src dst len (StackPart sp))
    (b : StatusBatch (r.state k).cpu.external src dst len) (front : Flow r k l (StackPart sp))
    (_bound : sp.toNat ≤ 0x1600000) : StatusMoved r k u src dst len (StackPart sp) :=
  ⟨(front.allow fun _ => Or.inl).trans a.flow,fun j lt off =>
    (a.copied j lt off).trans (front.frame _ (b.source.place j lt).protectedByte off)⟩

theorem StatusMoved.after (a : StatusMoved r k l src dst len (StackPart sp))
    (b : StatusBatch (r.state k).cpu.external src dst len) (back : Flow r l u (StackPart sp))
    (bound : sp.toNat ≤ 0x1600000) : StatusMoved r k u src dst len (StackPart sp) :=
  ⟨a.flow.trans (back.allow fun _ => Or.inl),fun j lt off =>
    (back.away bound (b.target.place j lt)).trans (a.copied j lt off)⟩

private theorem statusMemcpy (o : Ordinary r) (h : Reached r k root 0x206e60)
    (map : Mapped r k root) (room : Cell (r.state k).cpu.external (sp-8))
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (low : ret.toNat < 2^32) (batch : StatusBatch (r.state k).cpu.external src dst len)
    (di : reg (stage r k) 7 = virtualAt (dst 0)) (si : reg (stage r k) 6 = virtualAt (src 0))
    (dx : reg (stage r k) 2 = num len) (pos : 0 < len) (cap : len ≤ 4096) :
    let l := k+7+5*len+2
    Reached r l root ret ∧ reg (stage r l) 4 = sp+8 ∧
      (∀ j, j ∉ copyClobbers → reg (stage r l) j = reg (stage r k) j) ∧
      StatusMoved r k l src dst len (StackPart sp) := by
  have save : Pushed r k root 0x206e61 (sp-8) (reg (stage r k) 5) :=
    push o h (by rw [ptr]) room 0x55 (by unfold PushOpcode; decide) (by constructor; decide; decide; kernel_rfl)
  have nz : reg (stage r (k+1)) 2 ≠ 0 := by
    rw [save.regs 2 (by decide),dx]
    intro eq
    have size := num_small (i := len) (by omega)
    rw [eq] at size
    change 0 = len at size
    omega
  obtain ⟨start,_,dest,cx⟩ := memcpyStart o save.dest nz
  have front : Flow r k (k+7) (StackPart sp) :=
    (Flow.push save (Nat.le_of_eq (stackBelow room))).trans (.plain start.still)
  have ba := batch.grow front
  obtain ⟨prog,mv⟩ := statusByteLoop o start.dest (map.keep (start.still.high.trans save.high)) ba
    (dest.trans ((save.regs 7 (by decide)).trans di))
    ((start.kept 6 (by decide)).trans ((save.regs 6 (by decide)).trans si)) cx
    ((start.kept 2 (by decide)).trans ((save.regs 2 (by decide)).trans dx)) pos cap (Nat.le_refl len)
  have done : Reached r (k+7+5*len) root 0x206e80 := by
    simpa only [loopPc,Nat.lt_irrefl,↓reduceIte] using prog.dest
  have rbp : Contains (r.state (k+7+5*len)).cpu.external (sp-8) (reg (stage r k) 5) :=
    (Contains.move ⟨save.keep room,save.top⟩ start.still.frame).above
      (Nat.le_refl _) (mv.only ba room.lo)
  have restore : Popped r (k+7+5*len) root 0x206e81 (sp-8) 5 (reg (stage r k) 5) :=
    pop o done ((prog.regs 4 (by decide) (by decide)).trans
      ((start.kept 4 (by decide)).trans save.ptr)) rbp
      0x5d (by unfold PopOpcode; decide) (by decide) (by constructor; decide; decide; kernel_rfl)
  have size := top.hi
  have moved := (mv.weaken (Q := StackPart sp) (fun _ => False.elim)).before batch front (by omega)
  have after := (top.above (Nat.le_refl _) (moved.above batch top.lo)).move restore.below
  have back := leave o restore.dest (restore.ptr.trans (BitVec.sub_add_cancel _ _)) after low (by constructor; decide; decide; kernel_rfl)
  refine ⟨back.dest,back.val,?_,moved.after batch (.plain (restore.still.trans back.still)) (by omega)⟩
  intro j outside
  simp only [copyClobbers,List.mem_cons,List.not_mem_nil,or_false,not_or] at outside
  obtain ⟨n0,n1,n4,n7⟩ := outside
  rw [back.other j n4]
  by_cases eq : j = 5
  · subst j
    exact restore.val
  · rw [restore.regs j eq n4,prog.regs j n1 n7,
        start.kept j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨n0,n1,eq⟩),
        save.regs j n4]

theorem statusInvoke {toUser : Bool} (o : Ordinary r)
    (h : Reached r k root (Direct.atLoop toUser 0x205a47)) (map : Mapped r k root)
    (room : Space (r.state k).cpu.external sp 2) (ptr : reg (stage r k) 4 = sp)
    (batch : StatusBatch (r.state k).cpu.external src dst len)
    (di : reg (stage r k) 7 = virtualAt (dst 0)) (si : reg (stage r k) 6 = virtualAt (src 0))
    (dx : reg (stage r k) 2 = num len) (pos : 0 < len) (cap : len ≤ 4096) :
    let l := k+(10+5*len)
    Reached r l root (Direct.atLoop toUser 0x205a4c) ∧ reg (stage r l) 4 = sp ∧
      (∀ j, j ∉ copyClobbers → reg (stage r l) j = reg (stage r k) j) ∧
      StatusMoved r k l src dst len (StackPart sp) := by
  have entry : Pushed r k root 0x206e60 (sp-8) (Direct.atLoop toUser 0x205a4c) := by
    cases toUser
    · exact call o (p := 0x205a47) h (by rw [ptr]) room.fst 0x1414 (by constructor; decide; decide; kernel_rfl) (by decide)
    · exact call o (p := 0x205c77) h (by rw [ptr]) room.fst 0x11e4 (by constructor; decide; decide; kernel_rfl) (by decide)
  have bound := stackBelow room.fst
  have size := room.fst.hi
  have front := Flow.push entry (Nat.le_of_eq bound)
  obtain ⟨done,stack,regs,moved⟩ := statusMemcpy (ret := Direct.atLoop toUser 0x205a4c) o entry.dest
    (map.keep entry.high) (entry.keep room.rest.fst) entry.ptr ⟨entry.keep entry.entry,entry.top⟩
    (by cases toUser <;> decide) (batch.grow front)
    ((entry.regs 7 (by decide)).trans di) ((entry.regs 6 (by decide)).trans si)
    ((entry.regs 2 (by decide)).trans dx) pos cap
  have widen : ∀ x, StackPart (sp-8) x → StackPart sp x :=
    fun x hx => ⟨hx.1,by have := hx.2; omega⟩
  dsimp only
  rw [show k+(10+5*len) = k+1+7+5*len+2 by omega]
  refine ⟨done,stack.trans (BitVec.sub_add_cancel _ _),?_,
    (moved.weaken widen).before batch front (by omega)⟩
  exact fun j ne => (regs j ne).trans (entry.regs j (fun eq => ne (by rw [eq]; decide)))

private theorem StatusRange.restOf (a : StatusRange mem src n) (lt : cut < n) : StatusRange mem (rest src cut) (n-cut) := by
  refine ⟨fun j hj => a.place _ (by omega : cut+j < n),fun j hj =>
    a.present _ (by omega : cut+j < n),?_⟩
  intro j hj
  unfold rest
  rw [Nat.add_zero,←a.linear cut lt,BitVec.add_assoc,num_add,a.linear _ (by omega)]

theorem StatusBatch.restOf (b : StatusBatch mem src dst n) (lt : cut < n) :
    StatusBatch mem (rest src cut) (rest dst cut) (n-cut) := by
  refine ⟨b.source.restOf lt,b.target.restOf lt,?_,?_⟩
  · intro i hi j hj
    exact b.separate (cut+i) (by omega) (cut+j) (by omega)
  · intro i hi j hj e
    exact Nat.add_left_cancel (b.unique (cut+i) (by omega) (cut+j) (by omega) e)

theorem StatusMoved.append (b : StatusBatch (r.state k).cpu.external src dst n) (le : cut ≤ n)
    (left : StatusMoved r k l src dst cut P)
    (right : StatusMoved r l u (rest src cut) (rest dst cut) (n-cut) P)
    (scratch : ∀ i < n, ¬ P (dst i)) : StatusMoved r k u src dst n P := by
  refine ⟨(left.flow.join right.flow).allow ?_,?_⟩
  · intro x hx
    rcases hx with (p | ⟨j,hj,hx⟩) | (p | ⟨j,hj,hx⟩)
    · exact .inl p
    · exact .inr ⟨j,by omega,hx⟩
    · exact .inl p
    · exact .inr ⟨cut+j,by omega,hx⟩
  · intro i hi off
    by_cases early : i < cut
    · refine (right.flow.frame _ (b.target.place i hi).protectedByte ?_).trans
        (left.copied i early off)
      rintro (p | ⟨j,hj,eq⟩)
      · exact scratch i hi p
      · have := b.unique i hi (cut+j) (by omega) eq
        omega
    · have atDst := right.copied (i-cut) (by omega)
      unfold rest at atDst
      rw [Nat.add_sub_of_le (by omega : cut ≤ i)] at atDst
      refine (atDst off).trans (left.flow.frame _ (b.source.place i hi).protectedByte ?_)
      rintro (p | ⟨j,hj,eq⟩)
      · exact off p
      · exact b.separate i hi j (by omega) eq

theorem StatusMoved.table (mv : StatusMoved r k l src dst n (StackPart sp))
    (b : StatusBatch (r.state k).cpu.external src dst n) (bound : sp.toNat ≤ 0x1600000)
    (x : Word) (hx : TableBytes c6iMetalLayout x) :
    (r.state l).cpu.external[x]? = (r.state k).cpu.external[x]? := by
  apply mv.flow.frame x (.inr (.inl hx))
  rintro (h | ⟨i,hi,rfl⟩)
  · have low : 0x1a00000 ≤ x.toNat := hx.1
    exact Nat.not_lt_of_ge (by omega) h.2
  · exact (b.target.place i hi).noTable hx

theorem StatusMoved.row (mv : StatusMoved r k l src dst n (StackPart sp))
    (b : StatusBatch (r.state k).cpu.external src dst n)
    {who : Fin 16} (row : BulkRow who (r.state k).cpu.external) :
    BulkRow who (r.state l).cpu.external := by
  have eq (x : Word) (lo : x.toNat < 0x220000) :
      (r.state l).cpu.external[x]? = (r.state k).cpu.external[x]? := by
    apply mv.flow.frame x (.inl (by omega))
    rintro (h | ⟨i,hi,rfl⟩)
    · have := h.1; omega
    · have := (b.target.place i hi).bounds.1; omega
  exact row.preserve eq

end Direct
end JobChannel.HTTPS.Agent.Low
