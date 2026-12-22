import X86Proofs.Instructions.Cmp.Generated.MImm32.Triple
import X86Proofs.Instructions.Bt.Generated.RR.Triple
import X86Proofs.Instructions.Shl.Generated.Cl.Triple
import X86Proofs.Instructions.Test.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Or.Generated.RR.Triple
import Harness.Proofs.ProbePages
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.RM.Triple
import Harness.Proofs.PipeDescriptorFields
import Harness.Proofs.RamfsCoreOps
import Harness.Proofs.MemcpyCall
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart)

namespace Direct
open X86Proofs.CFG X86Proofs.Lift X86Proofs.VM Pipes Transfer
variable {r : KernelRun} {k l u n len i : Nat} {root p a x sp ret : Word} {t : Cpu}
  {src dst : Nat → Word} {mem : Ram} {P Q : Word → Prop} {b : BitVec 8}

def BufferPlace (x : Word) :=
  0x629980 ≤ x.toNat ∧ x.toNat < 0x1200000 ∨
  2^32 ≤ x.toNat ∧ x.toNat < 2^38

private theorem BufferPlace.bounds (h : BufferPlace x) : 0x629980 ≤ x.toNat ∧ x.toNat < 2^38 := by
  unfold BufferPlace at h
  omega

private theorem BufferPlace.writable (h : BufferPlace x) (lo : x.toNat < 2^32) (live : (mem[x]?).isSome) :
    Writable mem x 1 := by
  unfold BufferPlace at h
  refine ⟨⟨by omega,by unfold ceiling; omega,?_⟩,?_⟩
  · intro i lt
    simpa [show i = 0 by omega] using live
  · intro i lt hit
    have high := hit.1
    rw [show i = 0 by omega,show x + BitVec.ofNat 64 0 = x by simp] at high
    have : 0x1600000 ≤ c6iMetalLayout.pageTables.base.toNat := by decide
    omega

private theorem BufferPlace.protectedByte (a : BufferPlace x) : Protected x := by
  rcases a with h | h
  · exact .inl (by omega)
  · exact .inr (.inr h.1)

private theorem readBufferInput (o : Ordinary r) (h : Reached r k root 0x206e70)
    (map : Mapped r k root) (a : BufferPlace x) (eq : input (stage r k) = virtualAt x)
    (live : ((r.state k).cpu.external[x]?).isSome) :
    Changed r k root 0x206e74 7 ((memLoad (r.state k).cpu.external x 8).setWidth 64) := by
  by_cases lo : x.toNat < 2^32
  · rw [virtualAt,ite_eq_left lo] at eq
    rw [←stage_ram] at live ⊢
    have rd := (a.writable lo live).toBacked
    rw [←Backed.load (n := 8) rd]
    exact lowLoad o h eq rd
  · rw [virtualAt,ite_eq_right lo] at eq
    exact highLoad o h map ⟨Nat.le_of_not_lt lo,a.bounds.2,live⟩ eq

private theorem writeBufferOutput (h : Reached r k root 0x206e74)
    (map : Mapped r k root) (a : BufferPlace x) (eq : output (stage r k) = virtualAt x)
    (live : ((r.state k).cpu.external[x]?).isSome) :
    ∃ t, @Store (binding r k) root (stage r k) t 0x206e78 x 8 ((reg (stage r k) 7).setWidth 8) := by
  by_cases lo : x.toNat < 2^32
  · rw [virtualAt,ite_eq_left lo] at eq
    rw [←stage_ram] at live
    exact lowStore h eq (a.writable lo live)
  · rw [virtualAt,ite_eq_right lo] at eq
    exact highStore h map ⟨Nat.le_of_not_lt lo,a.bounds.2,live⟩ eq

private theorem noBufferIssue (kernel : Kernel) (h : EffectAt r k root t p a b)
    (place : BufferPlace a) : NoIssue r k := by
  constructor
  intro σ m action sync env empty count
  apply Device.quiet sync env _ empty (count.trans (h.cpu kernel).2.symm)
  obtain ⟨bus,link,cfg⟩ := actual kernel r k
  have same : m.bus.cfg = Boot.card r.world.deviceMac :=
    (congrArg NicState.cfg (sync.device.nic.symm.trans link.nic)).trans cfg
  intro mem found x hit
  rw [(h.cpu kernel).1] at found
  cases found
  rw [same] at hit
  refine (memStore_getElem?_of_ne _ _ _ _ ?_).symm
  intro i hi eq
  rw [show i = 0 by change i < 1 at hi; omega,show a + BitVec.ofNat 64 0 = a by simp] at eq
  exact place.protectedByte.excluded (eq.symm ▸ hit)

private theorem bufferStoreFlow (o : Ordinary r) (cov : r.Covered k) (h : EffectAt r k root t p a b)
    (place : BufferPlace a) : Flow r k (k+1) (fun x => x = a) := by
  letI := binding r k
  have ok : quietResult r k t := h.processor o.booted
  have keep : ∀ x, Protected x → x ≠ a →
      (r.state (k+1)).cpu.external[x]? = (r.state k).cpu.external[x]? := by
    intro x hx ne
    rw [physicalByte o.booted cov h x hx]
    refine memStore_getElem?_of_ne _ _ _ _ ?_
    intro i hi eq
    rw [show i = 0 by change i < 1 at hi; omega,show a + BitVec.ofNat 64 0 = a by simp] at eq
    exact ne eq.symm
  refine ⟨by omega,?_,?_,?_,keep,?_⟩
  · intro j lo hi
    rw [show j = k by omega]
    exact noBufferIssue o.booted h place
  · rw [ok.next o]
    exact h.fixed
  · intro j lo hi x low ne
    rw [show j = k by omega]
    exact keep x (.inl (by omega)) ne
  · intro x hx live
    rw [physicalByte o.booted cov h x hx]
    exact memStore_isSome _ _ _ _ live

private theorem bufferPair (o : Ordinary r) (h : Reached r k root 0x206e70)
    (map : Mapped r k root) (src : BufferPlace a) (dst : BufferPlace x)
    (ia : input (stage r k) = virtualAt a) (oa : output (stage r k) = virtualAt x)
    (read : ((r.state k).cpu.external[a]?).isSome)
    (write : ((r.state k).cpu.external[x]?).isSome) : Pair r k root a x := by
  have load := readBufferInput o h map src ia read
  have transit : Flow r k (k+1) (fun y => y = x) := Flow.plain load.still
  have out : output (stage r (k+1)) = virtualAt x := by
    unfold output
    rw [load.other 0 (by decide),load.other 1 (by decide)]
    exact oa
  obtain ⟨cpu,store⟩ := writeBufferOutput load.dest (map.keep load.high) dst out
    (transit.live _ dst.protectedByte write)
  letI := binding r (k+1)
  let v := (reg (stage r (k+1)) 7).setWidth 8
  have eff : EffectAt r (k+1) root cpu 0x206e78 x v := store.toWriteEdge
  have step : quietResult r (k+1) cpu := eff.processor o.booted
  refine ⟨step.atNext o store.ready store.pc load.dest.covered,transit.trans (bufferStoreFlow o load.dest.covered eff dst),?_,?_⟩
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

structure BufferRange (m : Ram) (src : Nat → Word) (len : Nat) : Prop where
  place : ∀ i < len, BufferPlace (src i)
  present : ∀ i < len, (m[src i]?).isSome
  linear : ∀ i < len, virtualAt (src 0) + num i = virtualAt (src i)

structure BufferBatch (m : Ram) (src dst : Nat → Word) (len : Nat) : Prop where
  source : BufferRange m src len
  target : BufferRange m dst len
  separate : ∀ i < len, ∀ j < len, src i ≠ dst j
  unique : ∀ i < len, ∀ j < len, dst i = dst j → i = j

private theorem BufferRange.grow (a : BufferRange (r.state k).cpu.external src len) (h : Flow r k l P) :
    BufferRange (r.state l).cpu.external src len :=
  ⟨a.place,fun j lt => h.live _ (a.place j lt).protectedByte (a.present j lt),a.linear⟩

private theorem BufferBatch.grow (a : BufferBatch (r.state k).cpu.external src dst len) (h : Flow r k l P) :
    BufferBatch (r.state l).cpu.external src dst len :=
  ⟨a.source.grow h,a.target.grow h,a.separate,a.unique⟩

private theorem BufferPlace.noTable (a : BufferPlace x) (t : TableBytes c6iMetalLayout x) : False := by
  have low : 0x1a00000 ≤ x.toNat := t.1
  have high : x.toNat < 0x21a00000 := t.2
  unfold BufferPlace at a
  omega

private theorem bufferByteStep (o : Ordinary r) (h : Reached r k root 0x206e70) (map : Mapped r k root)
    (batch : BufferBatch (r.state k).cpu.external src dst len)
    (ax : reg (stage r k) 0 = virtualAt (dst 0)) (si : reg (stage r k) 6 = virtualAt (src 0))
    (cx : reg (stage r k) 1 = num i) (dx : reg (stage r k) 2 = num len)
    (lt : i < len) (cap : len ≤ 4096) :
    Progress r k (k+5) root (i+1) len ∧ Flow r k (k+5) (fun x => x = dst i) ∧
      (r.state (k+5)).cpu.external[dst i]? = (r.state k).cpu.external[src i]? := by
  have a := bufferPair o h map (batch.source.place i lt) (batch.target.place i lt)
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

private theorem BufferRange.take (a : BufferRange mem src len) (le : i ≤ len) : BufferRange mem src i :=
  ⟨fun j hj => a.place j (by omega),fun j hj => a.present j (by omega),
    fun j hj => a.linear j (by omega)⟩

private theorem BufferBatch.take (a : BufferBatch mem src dst len) (le : i ≤ len) : BufferBatch mem src dst i :=
  ⟨a.source.take le,a.target.take le,fun i hi j hj => a.separate i (by omega) j (by omega),
    fun i hi j hj => a.unique i (by omega) j (by omega)⟩

private theorem Moved.mappedBuffer (a : Moved r k l src dst len P)
    (batch : BufferBatch (r.state k).cpu.external src dst len)
    (map : Mapped r k root) (sep : ∀ x, TableBytes c6iMetalLayout x → ¬ P x) :
    Mapped r l root := by
  apply a.flow.mapped map
  intro x hit hx
  rcases hx with left | ⟨j,hj,rfl⟩
  · exact sep x hit left
  · exact (batch.target.place j hj).noTable hit

private theorem Moved.advanceBuffer (a : Moved r k l src dst i (fun _ => False))
    (batch : BufferBatch (r.state k).cpu.external src dst len) (lt : i < len)
    (step : Flow r l u (fun x => x = dst i))
    (new : (r.state u).cpu.external[dst i]? = (r.state l).cpu.external[src i]?) :
    Moved r k u src dst (i+1) (fun _ => False) := by
  refine ⟨(a.flow.join step).allow ?_,?_⟩
  · intro x hx
    right
    rcases hx with (bad | ⟨j,hj,hx⟩) | hx
    · contradiction
    · exact ⟨j,by omega,hx⟩
    · exact ⟨i,by omega,hx⟩
  · intro j hj
    by_cases eq : j = i
    · subst j
      refine new.trans (a.flow.frame _ (batch.source.place i lt).protectedByte ?_)
      rintro (bad | ⟨q,hq,eq⟩)
      · contradiction
      exact batch.separate i lt q (by omega) eq
    · refine (step.frame _ (batch.target.place j (by omega)).protectedByte ?_).trans
        (a.copied j (by omega))
      exact fun hit => eq (batch.unique j (by omega) i lt hit)

private theorem bufferByteLoop (o : Ordinary r) (h : Reached r k root 0x206e70) (map : Mapped r k root)
    (batch : BufferBatch (r.state k).cpu.external src dst len)
    (ax : reg (stage r k) 0 = virtualAt (dst 0)) (si : reg (stage r k) 6 = virtualAt (src 0))
    (cx : reg (stage r k) 1 = 0) (dx : reg (stage r k) 2 = num len)
    (pos : 0 < len) (cap : len ≤ 4096) (hi : i ≤ len) :
    Progress r k (k+5*i) root i len ∧ Moved r k (k+5*i) src dst i (fun _ => False) := by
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
    obtain ⟨next,step,done⟩ := bufferByteStep o here
      (prev.mappedBuffer (batch.take (by omega)) map (fun _ _ => id)) (batch.grow prev.flow)
      ((run.regs 0 (by decide) (by decide)).trans ax)
      ((run.regs 6 (by decide) (by decide)).trans si) run.val
      ((run.regs 2 (by decide) (by decide)).trans dx) lt cap
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ⟨⟨next.dest,next.val,fun j n1 n7 =>
      (next.regs j n1 n7).trans (run.regs j n1 n7)⟩,prev.advanceBuffer batch lt step done⟩

private theorem BufferPlace.away (a : BufferPlace x) (lo : 0x1200000 ≤ x.toNat) (hi : x.toNat < 0x1600000) :
    False := by unfold BufferPlace at a; omega

private theorem BufferRange.away (a : BufferRange mem dst len) (lo : 0x1200000 ≤ x.toNat)
    (hi : x.toNat < 0x1600000) : ¬ Seen dst len x := by
  rintro ⟨j,hj,rfl⟩
  exact (a.place j hj).away lo hi

private theorem Flow.bufferAway (h : Flow r k l (StackPart sp))
    (bound : sp.toNat ≤ 0x1600000) (hx : BufferPlace x) :
    (r.state l).cpu.external[x]? = (r.state k).cpu.external[x]? :=
  h.frame x hx.protectedByte (fun hit => hx.away hit.1 (Nat.lt_of_lt_of_le hit.2 bound))

private theorem Moved.aboveBuffer (a : Moved r k l src dst len (StackPart sp))
    (b : BufferBatch (r.state k).cpu.external src dst len)
    (lo : 0x1200000 ≤ sp.toNat) :
    Above (r.state l).cpu.external (r.state k).cpu.external sp := by
  intro x hx top
  apply a.flow.frame x (.inl top)
  exact fun bad => bad.elim (fun h => Nat.not_lt_of_ge hx h.2)
    (b.target.away (by omega) top)

private theorem Moved.onlyBuffer (a : Moved r k l src dst len (fun _ => False))
    (b : BufferBatch (r.state k).cpu.external src dst len)
    (lo : 0x1200000 ≤ sp.toNat) :
    Above (r.state l).cpu.external (r.state k).cpu.external sp := by
  intro x hx top
  apply a.flow.frame x (.inl top)
  exact fun bad => bad.elim id (b.target.away (by omega) top)

private theorem Moved.beforeBuffer (a : Moved r l u src dst len (StackPart sp))
    (b : BufferBatch (r.state k).cpu.external src dst len) (front : Flow r k l (StackPart sp))
    (bound : sp.toNat ≤ 0x1600000) : Moved r k u src dst len (StackPart sp) :=
  ⟨(front.allow fun _ => Or.inl).trans a.flow,fun j lt =>
    (a.copied j lt).trans (front.bufferAway bound (b.source.place j lt))⟩

private theorem Moved.afterBuffer (a : Moved r k l src dst len (StackPart sp))
    (b : BufferBatch (r.state k).cpu.external src dst len) (back : Flow r l u (StackPart sp))
    (bound : sp.toNat ≤ 0x1600000) : Moved r k u src dst len (StackPart sp) :=
  ⟨a.flow.trans (back.allow fun _ => Or.inl),fun j lt =>
    (back.bufferAway bound (b.target.place j lt)).trans (a.copied j lt)⟩

private theorem bufferMemcpy (o : Ordinary r) (h : Reached r k root 0x206e60)
    (map : Mapped r k root) (room : Cell (r.state k).cpu.external (sp-8))
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (low : ret.toNat < 2^32) (batch : BufferBatch (r.state k).cpu.external src dst len)
    (di : reg (stage r k) 7 = virtualAt (dst 0)) (si : reg (stage r k) 6 = virtualAt (src 0))
    (dx : reg (stage r k) 2 = num len) (pos : 0 < len) (cap : len ≤ 4096) :
    let l := k+7+5*len+2
    Reached r l root ret ∧ reg (stage r l) 4 = sp+8 ∧
      (∀ j, j ∉ copyClobbers → reg (stage r l) j = reg (stage r k) j) ∧
      Moved r k l src dst len (StackPart sp) := by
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
  obtain ⟨prog,mv⟩ := bufferByteLoop o start.dest (map.keep (start.still.high.trans save.high)) ba
    (dest.trans ((save.regs 7 (by decide)).trans di))
    ((start.kept 6 (by decide)).trans ((save.regs 6 (by decide)).trans si)) cx
    ((start.kept 2 (by decide)).trans ((save.regs 2 (by decide)).trans dx)) pos cap (Nat.le_refl len)
  have done : Reached r (k+7+5*len) root 0x206e80 := by
    simpa only [loopPc,Nat.lt_irrefl,↓reduceIte] using prog.dest
  have rbp : Contains (r.state (k+7+5*len)).cpu.external (sp-8) (reg (stage r k) 5) :=
    (Contains.move ⟨save.keep room,save.top⟩ start.still.frame).above
      (Nat.le_refl _) (mv.onlyBuffer ba room.lo)
  have restore : Popped r (k+7+5*len) root 0x206e81 (sp-8) 5 (reg (stage r k) 5) :=
    pop o done ((prog.regs 4 (by decide) (by decide)).trans
      ((start.kept 4 (by decide)).trans save.ptr)) rbp
      0x5d (by unfold PopOpcode; decide) (by decide) (by constructor; decide; decide; kernel_rfl)
  have size := top.hi
  have moved := (mv.weaken (Q := StackPart sp) (fun _ => False.elim)).beforeBuffer batch front (by omega)
  have after := (top.above (Nat.le_refl _) (moved.aboveBuffer batch top.lo)).move restore.below
  have back := leave o restore.dest (restore.ptr.trans (BitVec.sub_add_cancel _ _)) after low (by constructor; decide; decide; kernel_rfl)
  refine ⟨back.dest,back.val,?_,moved.afterBuffer batch (.plain (restore.still.trans back.still)) (by omega)⟩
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

end Direct

namespace Ramfs.Pinned

def ramfs_read_kernel : List UInt8 := [
  0x55,
  0x48, 0x89, 0xe5,
  0x41, 0x57,
  0x41, 0x56,
  0x41, 0x55,
  0x41, 0x54,
  0x53,
  0x50,
  0x48, 0x89, 0x55, 0xd0,
  0x89, 0xf8,
  0x4c, 0x69, 0xe8, 0x68, 0x20, 0x00, 0x00,
  0x49, 0x8b, 0x85, 0xe8, 0x2a, 0x22, 0x00,
  0x48, 0x29, 0xf0,
  0x0f, 0x86, 0xa4, 0x00, 0x00, 0x00,
  0x48, 0x89, 0xcb,
  0x48, 0x39, 0xc8,
  0x48, 0x0f, 0x42, 0xd8,
  0x48, 0x85, 0xdb,
  0x0f, 0x84, 0x93, 0x00, 0x00, 0x00,
  0x49, 0x89, 0xf7,
  0x45, 0x31, 0xf6,
  0xeb, 0x45,
  0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
  0xff, 0xc9,
  0x48, 0xc1, 0xe1, 0x0c,
  0x48, 0x03, 0x0d, 0x23, 0x9c, 0x00, 0x00,
  0x48, 0x89, 0xca,
  0x48, 0xc1, 0xea, 0x20,
  0x48, 0xbe, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0xff, 0xff,
  0x48, 0x01, 0xce,
  0x48, 0x85, 0xd2,
  0x48, 0x0f, 0x44, 0xf1,
  0x48, 0x01, 0xc6,
  0x4c, 0x89, 0xe2,
  0xe8, 0x5d, 0x3a, 0x00, 0x00,
  0x4d, 0x01, 0xe6,
  0x49, 0x39, 0xde,
  0x73, 0x46,
  0x4b, 0x8d, 0x0c, 0x3e,
  0x89, 0xc8,
  0x25, 0xff, 0x0f, 0x00, 0x00,
  0xba, 0x00, 0x10, 0x00, 0x00,
  0x48, 0x29, 0xc2,
  0x49, 0x89, 0xdc,
  0x4d, 0x29, 0xf4,
  0x4c, 0x39, 0xe2,
  0x4c, 0x0f, 0x42, 0xe2,
  0x48, 0xc1, 0xe9, 0x0c,
  0x41, 0x8b, 0x8c, 0x8d, 0x48, 0x2b, 0x22, 0x00,
  0x48, 0x8b, 0x55, 0xd0,
  0x4a, 0x8d, 0x3c, 0x32,
  0x85, 0xc9,
  0x75, 0x8d,
  0x31, 0xf6,
  0x4c, 0x89, 0xe2,
  0xe8, 0xa3, 0x3a, 0x00, 0x00,
  0xeb, 0xb4,
  0x31, 0xdb,
  0x48, 0x89, 0xd8,
  0x48, 0x83, 0xc4, 0x08,
  0x5b,
  0x41, 0x5c,
  0x41, 0x5d,
  0x41, 0x5e,
  0x41, 0x5f,
  0x5d,
  0xc3]

def ramfs_write_kernel : List UInt8 := [
  0x55,
  0x48, 0x89, 0xe5,
  0x41, 0x57,
  0x41, 0x56,
  0x41, 0x55,
  0x41, 0x54,
  0x53,
  0x48, 0x83, 0xec, 0x48,
  0x48, 0x89, 0x55, 0xa0,
  0x48, 0x85, 0xc9,
  0x0f, 0x84, 0xdf, 0x02, 0x00, 0x00,
  0x48, 0x89, 0xf3,
  0x48, 0xc7, 0xc0, 0xe4, 0xff, 0xff, 0xff,
  0x48, 0x81, 0xfe, 0xff, 0xff, 0x7f, 0x00,
  0x0f, 0x87, 0xea, 0x02, 0x00, 0x00,
  0x49, 0x89, 0xce,
  0xb9, 0x00, 0x00, 0x80, 0x00,
  0x48, 0x29, 0xd9,
  0x4c, 0x39, 0xf1,
  0x0f, 0x82, 0xd6, 0x02, 0x00, 0x00,
  0x89, 0xf8,
  0x48, 0x69, 0xc0, 0x68, 0x20, 0x00, 0x00,
  0x48, 0x89, 0x45, 0xd0,
  0x48, 0x8b, 0x80, 0xe8, 0x2a, 0x22, 0x00,
  0x48, 0x39, 0xd8,
  0x73, 0x6d,
  0x89, 0xc1,
  0x81, 0xe1, 0xff, 0x0f, 0x00, 0x00,
  0x74, 0x63,
  0x48, 0x89, 0xc2,
  0x48, 0xc1, 0xea, 0x0c,
  0x48, 0x8b, 0x75, 0xd0,
  0x8b, 0xb4, 0x96, 0x48, 0x2b, 0x22, 0x00,
  0x85, 0xf6,
  0x74, 0x4d,
  0x48, 0x89, 0xc2,
  0x48, 0x81, 0xe2, 0x00, 0xf0, 0xff, 0xff,
  0x48, 0x81, 0xc2, 0x00, 0x10, 0x00, 0x00,
  0x48, 0x39, 0xda,
  0x48, 0x0f, 0x43, 0xd3,
  0xff, 0xce,
  0x48, 0xc1, 0xe6, 0x0c,
  0x48, 0x03, 0x35, 0xe9, 0x9a, 0x00, 0x00,
  0x49, 0x89, 0xf0,
  0x49, 0xc1, 0xe8, 0x20,
  0x48, 0xbf, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0xff, 0xff,
  0x48, 0x01, 0xf7,
  0x4d, 0x85, 0xc0,
  0x48, 0x0f, 0x44, 0xfe,
  0x48, 0x01, 0xcf,
  0x48, 0x29, 0xc2,
  0x31, 0xf6,
  0xe8, 0xb1, 0x39, 0x00, 0x00,
  0x48, 0x8b, 0x45, 0xd0,
  0x48, 0x8d, 0x80, 0xe8, 0x2a, 0x22, 0x00,
  0x48, 0x89, 0x45, 0xb0,
  0x48, 0x8b, 0x05, 0xb3, 0x9a, 0x00, 0x00,
  0x48, 0xc1, 0xe8, 0x12,
  0x48, 0x3d, 0x00, 0x00, 0x04, 0x00,
  0x41, 0xbf, 0x00, 0x00, 0x04, 0x00,
  0x4c, 0x0f, 0x42, 0xf8,
  0x45, 0x31, 0xe4,
  0x48, 0x89, 0x5d, 0xc0,
  0x4c, 0x89, 0x75, 0xc8,
  0x4c, 0x89, 0x7d, 0x98,
  0xeb, 0x51,
  0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
  0x8b, 0x02,
  0xff, 0xc8,
  0x48, 0xc1, 0xe0, 0x0c,
  0x48, 0x03, 0x05, 0x71, 0x9a, 0x00, 0x00,
  0x48, 0x89, 0xc1,
  0x48, 0xc1, 0xe9, 0x20,
  0x48, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0xff, 0xff,
  0x48, 0x8d, 0x3c, 0x10,
  0x48, 0x85, 0xc9,
  0x48, 0x0f, 0x44, 0xf8,
  0x4c, 0x01, 0xd7,
  0x48, 0x8b, 0x45, 0xa0,
  0x4a, 0x8d, 0x34, 0x20,
  0x4c, 0x89, 0xea,
  0xe8, 0xa2, 0x38, 0x00, 0x00,
  0x4d, 0x01, 0xec,
  0x31, 0xc0,
  0x85, 0xc0,
  0x0f, 0x85, 0xa6, 0x01, 0x00, 0x00,
  0x4c, 0x89, 0xf0,
  0x4c, 0x29, 0xe0,
  0x0f, 0x86, 0x9a, 0x01, 0x00, 0x00,
  0x49, 0x8d, 0x0c, 0x1c,
  0x41, 0x89, 0xca,
  0x41, 0x81, 0xe2, 0xff, 0x0f, 0x00, 0x00,
  0x41, 0xbd, 0x00, 0x10, 0x00, 0x00,
  0x4d, 0x29, 0xd5,
  0x49, 0x39, 0xc5,
  0x4c, 0x0f, 0x43, 0xe8,
  0x48, 0xc1, 0xe9, 0x0c,
  0x48, 0x8b, 0x45, 0xd0,
  0x48, 0x8d, 0x14, 0x88,
  0x48, 0x81, 0xc2, 0x48, 0x2b, 0x22, 0x00,
  0x83, 0xbc, 0x88, 0x48, 0x2b, 0x22, 0x00, 0x00,
  0x0f, 0x85, 0x6a, 0xff, 0xff, 0xff,
  0x48, 0x89, 0x55, 0xb8,
  0x4c, 0x89, 0x65, 0xa8,
  0x48, 0xc7, 0xc2, 0xe4, 0xff, 0xff, 0xff,
  0x48, 0x81, 0x3d, 0xd8, 0x99, 0x00, 0x00, 0x00, 0x00, 0x04, 0x00,
  0x0f, 0x82, 0x0a, 0x01, 0x00, 0x00,
  0x31, 0xdb,
  0x45, 0x31, 0xe4,
  0x0f, 0x1f, 0x44, 0x00, 0x00,
  0x4c, 0x8b, 0x35, 0xa1, 0x5c, 0x22, 0x00,
  0x4b, 0x8d, 0x34, 0x26,
  0x4c, 0x39, 0xfe,
  0xba, 0x00, 0x00, 0x00, 0x00,
  0x49, 0x0f, 0x43, 0xd7,
  0x48, 0x29, 0xd6,
  0x4c, 0x8b, 0x04, 0xf5, 0x00, 0x93, 0x42, 0x00,
  0x49, 0x83, 0xf8, 0xff,
  0x74, 0x48,
  0x48, 0x89, 0xf7,
  0x48, 0xc1, 0xe7, 0x12,
  0x48, 0x03, 0x3d, 0x8a, 0x99, 0x00, 0x00,
  0x31, 0xc9,
  0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x41, 0xb9, 0x01, 0x00, 0x00, 0x00,
  0x49, 0xd3, 0xe1,
  0x49, 0x0f, 0xa3, 0xc8,
  0x73, 0x31,
  0x48, 0xff, 0xc1,
  0x48, 0x81, 0xc7, 0x00, 0x10, 0x00, 0x00,
  0x48, 0x83, 0xf9, 0x40,
  0x75, 0xe1,
  0x31, 0xc9,
  0xf6, 0xc1, 0x03,
  0x74, 0x5f,
  0xeb, 0x7e,
  0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
  0xb9, 0x04, 0x00, 0x00, 0x00,
  0xf6, 0xc1, 0x03,
  0x74, 0x4b,
  0xeb, 0x6a,
  0x0f, 0x1f, 0x40, 0x00,
  0x4d, 0x09, 0xc1,
  0x4c, 0x89, 0x0c, 0xf5, 0x00, 0x93, 0x42, 0x00,
  0x48, 0x89, 0x35, 0x16, 0x5c, 0x22, 0x00,
  0x49, 0xc1, 0xe6, 0x06,
  0x49, 0x01, 0xde,
  0x48, 0xc1, 0xe2, 0x06,
  0x49, 0x29, 0xd6,
  0x49, 0x01, 0xce,
  0x4d, 0x89, 0xef,
  0x4d, 0x89, 0xd5,
  0xe8, 0x52, 0x38, 0x00, 0x00,
  0x4d, 0x89, 0xea,
  0x4d, 0x89, 0xfd,
  0x4c, 0x8b, 0x7d, 0x98,
  0xb9, 0x01, 0x00, 0x00, 0x00,
  0x4c, 0x89, 0xf0,
  0xf6, 0xc1, 0x03,
  0x75, 0x21,
  0x49, 0xff, 0xc4,
  0x48, 0x83, 0xc3, 0x40,
  0x4d, 0x39, 0xfc,
  0x0f, 0x85, 0x2b, 0xff, 0xff, 0xff,
  0x48, 0x8b, 0x5d, 0xc0,
  0x4c, 0x8b, 0x75, 0xc8,
  0x48, 0xc7, 0xc2, 0xe4, 0xff, 0xff, 0xff,
  0xeb, 0x1a,
  0x48, 0x89, 0xc2,
  0x48, 0x8b, 0x5d, 0xc0,
  0x4c, 0x8b, 0x75, 0xc8,
  0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x48, 0x85, 0xd2,
  0x48, 0x8b, 0x4d, 0xb8,
  0x78, 0x09,
  0x8d, 0x42, 0x01,
  0x89, 0x01,
  0x31, 0xc0,
  0xeb, 0x05,
  0xb8, 0x03, 0x00, 0x00, 0x00,
  0x48, 0x85, 0xd2,
  0x4c, 0x8b, 0x65, 0xa8,
  0x48, 0x8b, 0x55, 0xb8,
  0x0f, 0x89, 0x18, 0xfe, 0xff, 0xff,
  0xe9, 0x56, 0xfe, 0xff, 0xff,
  0x31, 0xc0,
  0xeb, 0x1e,
  0x4d, 0x85, 0xe4,
  0x48, 0xc7, 0xc0, 0xe4, 0xff, 0xff, 0xff,
  0x74, 0x12,
  0x4c, 0x01, 0xe3,
  0x48, 0x8b, 0x45, 0xb0,
  0x48, 0x3b, 0x18,
  0x76, 0x03,
  0x48, 0x89, 0x18,
  0x4c, 0x89, 0xe0,
  0x48, 0x83, 0xc4, 0x48,
  0x5b,
  0x41, 0x5c,
  0x41, 0x5d,
  0x41, 0x5e,
  0x41, 0x5f,
  0x5d,
  0xc3]

end Ramfs.Pinned

namespace Ramfs

variable {r : KernelRun} {k l n : Nat} {root sp : Word} {m m' : Ram}
  {i i' : Slot} {off done pos b j : Nat} {src dst : Nat → Word}

open _root_.JobChannel.HTTPS.Agent.Low.Direct
  (BufferBatch Moved virtualAt copyClobbers stackBelow)

def copyPC (wr : Bool) : Word := if wr then 0x2035b9 else 0x2033fe
def copyNext (wr : Bool) : Word := if wr then 0x2035be else 0x203403

theorem copyPage {wr : Bool} (o : Ordinary r)
    (h : Reached r k root (copyPC wr)) (map : Direct.Mapped r k root)
    (room : Space (r.state k).cpu.external sp 2) (ptr : reg (stage r k) 4 = sp)
    (batch : BufferBatch (r.state k).cpu.external src dst n)
    (di : reg (stage r k) 7 = virtualAt (dst 0)) (si : reg (stage r k) 6 = virtualAt (src 0))
    (dx : reg (stage r k) 2 = num n) (pos : 0 < n) (cap : n ≤ 4096) :
    let l := k+(10+5*n)
    Reached r l root (copyNext wr) ∧ reg (stage r l) 4 = sp ∧
      (∀ j, j ∉ copyClobbers → reg (stage r l) j = reg (stage r k) j) ∧
      Moved r k l src dst n (StackPart sp) := by
  have entry : Pushed r k root 0x206e60 (sp-8) (copyNext wr) := by
    cases wr
    · exact call o (p := 0x2033fe) h (by rw [ptr]) room.fst 0x3a5d
        (by constructor; decide; decide; kernel_rfl) (by decide)
    · exact call o (p := 0x2035b9) h (by rw [ptr]) room.fst 0x38a2
        (by constructor; decide; decide; kernel_rfl) (by decide)
  have bound := stackBelow room.fst
  have size := room.fst.hi
  have front := Flow.push entry (Nat.le_of_eq bound)
  obtain ⟨back,stack,regs,moved⟩ := Direct.bufferMemcpy (ret := copyNext wr) o entry.dest
    (map.keep entry.high) (entry.keep room.rest.fst) entry.ptr ⟨entry.keep entry.entry,entry.top⟩
    (by cases wr <;> decide) (batch.grow front)
    ((entry.regs 7 (by decide)).trans di) ((entry.regs 6 (by decide)).trans si)
    ((entry.regs 2 (by decide)).trans dx) pos cap
  have widen : ∀ x, StackPart (sp-8) x → StackPart sp x :=
    fun _ hx => ⟨hx.1,by have := hx.2; omega⟩
  dsimp only
  rw [show k+(10+5*n) = k+1+7+5*n+2 by omega]
  refine ⟨back,stack.trans (BitVec.sub_add_cancel _ _),?_,
    (moved.weaken widen).beforeBuffer batch front (by omega)⟩
  exact fun j ne => (regs j ne).trans (entry.regs j (fun eq => ne (by rw [eq]; decide)))

def pool (m : Ram) := memLoad m 0x20d000 64
def wordCount (m : Ram) := min ((memLoad m 0x20d008 64).toNat / 262144) 262144
def hint (m : Ram) := (memLoad m 0x4292e8 64).toNat
def capacity (m : Ram) := wordCount m * 64

def marked (m : Ram) (b : Nat) : Prop :=
  (memLoad m (num (0x429300 + 8 * ((b-1)/64))) 64).getLsbD ((b-1)%64) = true

def blockAddr (m : Ram) (b t : Nat) := pool m + num ((b-1)*4096 + t)
def physical (m : Ram) (b t : Nat) := ramReadByte m (blockAddr m b t)

def ramfsByte (m : Ram) (i : Slot) (pos : Nat) : UInt8 :=
  let b := blockNo m i (pos / 4096)
  if b = 0 then 0 else physical m b (pos % 4096)

def owns (m : Ram) (i : Slot) (j b : Nat) : Prop :=
  j < 2048 ∧ b ≠ 0 ∧ blockNo m i j = b

structure RamfsInvariants (m : Ram) : Prop where
  cursor : hint m < wordCount m
  size : ∀ i, fileSize m i ≤ 8388608
  parents : ∀ i, generation m i ≠ 0 → (parent m i).toNat < 256
  valid : ∀ {i j b}, owns m i j b →
    generation m i ≠ 0 ∧ i.val ≠ 0 ∧ j*4096 < fileSize m i ∧ b ≤ capacity m
  unique : ∀ {i j i' j' b}, owns m i j b → owns m i' j' b → i = i' ∧ j = j'
  bitmap : ∀ b, b ≠ 0 → b ≤ capacity m → (marked m b ↔ ∃ i j, owns m i j b)

theorem RamfsInvariants.used (inv : RamfsInvariants m) (h : owns m i j b) : marked m b :=
  (inv.bitmap b h.2.1 (inv.valid h).2.2.2).mpr ⟨i,j,h⟩

def chunk (pos remaining : Nat) := min (4096 - pos % 4096) remaining

theorem chunk_bounds (pos : Nat) (hn : 0 < n) :
    0 < chunk pos n ∧ chunk pos n ≤ n ∧ pos % 4096 + chunk pos n ≤ 4096 := by
  unfold chunk
  omega

theorem within_chunk (h : j < chunk pos n) :
    (pos+j)/4096 = pos/4096 ∧ (pos+j)%4096 = pos%4096 + j := by
  unfold chunk at h
  omega

inductive ReadPages (m m' : Ram) (i : Slot) (dst : Nat → Word) (off : Nat) :
    Nat → Nat → Prop
  | stop (d : Nat) : ReadPages m m' i dst off d 0
  | more (d left : Nat) (h : 0 < left)
      (bytes : ∀ j < chunk (off+d) left,
        let b := blockNo m i ((off+d)/4096)
        m'[dst (d+j)]? = some (if b = 0 then 0 else physical m b ((off+d)%4096+j)))
      (rest : ReadPages m m' i dst off (d + chunk (off+d) left) (left - chunk (off+d) left)) :
      ReadPages m m' i dst off d left

theorem ReadPages.byte (h : ReadPages m m' i dst off done n) :
    ∀ j < n, m'[dst (done+j)]? = some (ramfsByte m i (off+(done+j))) := by
  induction h with
  | stop => intro j hj; omega
  | more d left positive bytes _ ih =>
    intro j hj
    by_cases front : j < chunk (off+d) left
    · obtain ⟨page,idx⟩ := within_chunk front
      rw [← Nat.add_assoc off, ramfsByte, page, idx]
      exact bytes j front
    · have := ih (j-chunk (off+d) left) (by omega)
      rwa [show d + chunk (off+d) left + (j - chunk (off+d) left) = d+j by omega] at this

def readLen (m : Ram) (i : Slot) (off len : Nat) := min len (fileSize m i - off)

def touches (off done j : Nat) : Prop := j*4096 < off + done ∧ off < j*4096 + 4096

def fresh (m m' : Ram) (i : Slot) (j b : Nat) : Prop :=
  owns m' i j b ∧ blockNo m i j = 0

structure WriteTables (m m' : Ram) (i : Slot) (off done : Nat) : Prop where
  live : generation m i ≠ 0
  nonzero : i.val ≠ 0
  positive : 0 < done
  limit : off + done ≤ 8388608
  physBase : pool m' = pool m
  words : wordCount m' = wordCount m
  cursor : hint m' < wordCount m'
  ids : ∀ u, generation m' u = generation m u
  parents : ∀ u, parent m' u = parent m u
  endPos : fileSize m' i = max (fileSize m i) (off + done)
  otherSize : ∀ u, u ≠ i → fileSize m' u = fileSize m u
  reuse : ∀ {u j b}, owns m u j b → blockNo m' u j = b
  installed : ∀ j, touches off done j → blockNo m' i j ≠ 0
  changed : ∀ u j, j < 2048 → blockNo m' u j ≠ blockNo m u j →
    u = i ∧ touches off done j ∧ blockNo m u j = 0 ∧
    blockNo m' u j ≤ capacity m ∧ ¬ marked m (blockNo m' u j)
  separate : ∀ {j j' b}, fresh m m' i j b → fresh m m' i j' b → j = j'
  bits : ∀ b, b ≠ 0 → b ≤ capacity m →
    (marked m' b ↔ marked m b ∨ ∃ j, fresh m m' i j b)

theorem WriteTables.classify (t : WriteTables m m' i off done)
    (h : owns m' i' j b) : owns m i' j b ∨
      (i' = i ∧ fresh m m' i' j b ∧ touches off done j ∧ b ≤ capacity m ∧ ¬ marked m b) := by
  by_cases same : blockNo m' i' j = blockNo m i' j
  · exact .inl ⟨h.1,h.2.1,same.symm.trans h.2.2⟩
  obtain ⟨hi,hit,free,small,clear⟩ := t.changed i' j h.1 same
  rw [h.2.2] at small clear
  exact .inr ⟨hi,⟨h,free⟩,hit,small,clear⟩

theorem WriteTables.preserve (t : WriteTables m m' i off done) (inv : RamfsInvariants m) :
    RamfsInvariants m' := by
  have cap : capacity m' = capacity m := by unfold capacity; rw [t.words]
  refine ⟨t.cursor, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    by_cases eq : u = i
    · subst u
      rw [t.endPos]
      exact Nat.max_le.mpr ⟨inv.size i,t.limit⟩
    rw [t.otherSize u eq]
    exact inv.size u
  · intro u live
    rw [t.ids] at live
    rw [t.parents]
    exact inv.parents u live
  · intro u j b h
    rw [t.ids,cap]
    rcases t.classify h with old | ⟨rfl,_,hit,small,_⟩
    · obtain ⟨live,idx,lt,small⟩ := inv.valid old
      refine ⟨live,idx,?_,small⟩
      by_cases e : u = i
      · subst u; rw [t.endPos]; omega
      rw [t.otherSize u e]; exact lt
    · refine ⟨t.live,t.nonzero,?_,small⟩
      rw [t.endPos]
      exact Nat.lt_of_lt_of_le hit.1 (Nat.le_max_right _ _)
  · intro u j v q b a c
    rcases t.classify a with old | ⟨eu,fu,_,_,nu⟩ <;>
      rcases t.classify c with old' | ⟨ev,fv,_,_,nv⟩
    · exact inv.unique old old'
    · exact False.elim (nv (inv.used old))
    · exact False.elim (nu (inv.used old'))
    · subst u; subst v
      exact ⟨rfl,t.separate fu fv⟩
  · intro b nz small
    rw [cap] at small
    rw [t.bits b nz small,inv.bitmap b nz small]
    constructor
    · rintro (⟨u,j,h⟩ | ⟨j,h⟩)
      · exact ⟨u,j,h.1,nz,t.reuse h⟩
      · exact ⟨i,j,h.1⟩
    · rintro ⟨u,j,h⟩
      rcases t.classify h with old | ⟨eq,f,_⟩
      · exact .inl ⟨u,j,old⟩
      · subst u; exact .inr ⟨j,f⟩

end Ramfs

namespace Ramfs

variable {m m' : Ram} {i u : Slot} {off done pos n j b : Nat} {src : Nat → Word}

inductive PayloadPages (m m' : Ram) (i : Slot) (src : Nat → Word) (off : Nat) :
    Nat → Nat → Prop
  | stop (d : Nat) : PayloadPages m m' i src off d 0
  | more (d left : Nat) (h : 0 < left)
      (copy : ∀ j < chunk (off+d) left,
        physical m' (blockNo m' i ((off+d)/4096)) ((off+d)%4096+j) =
          ramReadByte m (src (d+j)))
      (rest : PayloadPages m m' i src off (d + chunk (off+d) left) (left - chunk (off+d) left)) :
      PayloadPages m m' i src off d left

theorem PayloadPages.byte (h : PayloadPages m m' i src off done n) :
    ∀ j < n, physical m' (blockNo m' i ((off+(done+j))/4096)) ((off+(done+j))%4096) =
      ramReadByte m (src (done+j)) := by
  induction h with
  | stop => intro j hj; omega
  | more d left positive copy _ ih =>
    intro j hj
    by_cases front : j < chunk (off+d) left
    · obtain ⟨page,idx⟩ := within_chunk front
      rw [← Nat.add_assoc off, page, idx]
      exact copy j front
    · have := ih (j-chunk (off+d) left) (by omega)
      rwa [show d + chunk (off+d) left + (j - chunk (off+d) left) = d+j by omega] at this

def overwritten (m m' : Ram) (i : Slot) (off done b t : Nat) : Prop :=
  ∃ j, owns m' i j b ∧ (blockNo m i j = 0 ∨
    (fileSize m i ≤ j*4096+t ∧ j*4096+t < off) ∨
    (off ≤ j*4096+t ∧ j*4096+t < off+done))

structure WritePages (m m' : Ram) (i : Slot) (src : Nat → Word) (off done : Nat) : Prop
    extends WriteTables m m' i off done where
  copies : PayloadPages m m' i src off 0 done
  zeroPage : ∀ {j b}, fresh m m' i j b → ∀ t < 4096,
    (j*4096+t < off ∨ off+done ≤ j*4096+t) → physical m' b t = 0
  gap : let sz := fileSize m i
        let b := blockNo m i (sz/4096)
        sz < off → sz % 4096 ≠ 0 → b ≠ 0 →
        ∀ t < min off ((sz/4096+1)*4096) - sz, physical m' b (sz%4096+t) = 0
  frame : ∀ b, b ≠ 0 → b ≤ capacity m → ∀ t < 4096, ¬ overwritten m m' i off done b t →
    physical m' b t = physical m b t

theorem WritePages.elsewhere (w : WritePages m m' i src off done) (inv : RamfsInvariants m)
    (lt : pos < 8388608) (away : u ≠ i ∨
      ((pos < off ∧ pos < fileSize m i) ∨ off+done ≤ pos)) :
    ramfsByte m' u pos = ramfsByte m u pos := by
  have small : pos / 4096 < 2048 := by omega
  have ix : pos/4096*4096 + pos%4096 = pos := by omega
  unfold ramfsByte
  dsimp only
  by_cases nz : blockNo m' u (pos/4096) = 0
  · have old : blockNo m u (pos/4096) = 0 := by
      by_cases eq : blockNo m' u (pos/4096) = blockNo m u (pos/4096)
      · exact eq.symm.trans nz
      exact (w.changed _ _ small eq).2.2.1
    rw [ite_eq_left nz,ite_eq_left old]
  have own : owns m' u (pos/4096) (blockNo m' u (pos/4096)) := ⟨small,nz,rfl⟩
  rw [ite_eq_right nz]
  rcases w.classify own with prev | ⟨eq,new,_⟩
  · rw [prev.2.2, ite_eq_right nz]
    apply w.frame _ nz (inv.valid prev).2.2.2 _ (by omega)
    rintro ⟨q,owner',touched⟩
    obtain ⟨same,eq⟩ := (w.preserve inv).unique own owner'
    subst u; subst q
    rw [ix] at touched
    have old : blockNo m i (pos/4096) ≠ 0 := by rw [prev.2.2]; exact nz
    rcases away with neq | a
    · exact neq rfl
    omega
  · subst u
    rw [ite_eq_left new.2]
    apply w.zeroPage new _ (by omega)
    rcases away with neq | a
    · exact False.elim (neq rfl)
    omega

theorem WritePages.hole (w : WritePages m m' i src off done) (inv : RamfsInvariants m)
    (lo : fileSize m i ≤ pos) (hi : pos < off) : ramfsByte m' i pos = 0 := by
  have bound := w.limit
  have small : pos/4096 < 2048 := by omega
  unfold ramfsByte
  dsimp only
  by_cases nz : blockNo m' i (pos/4096) = 0
  · exact ite_eq_left nz
  rw [ite_eq_right nz]
  have own : owns m' i (pos/4096) (blockNo m' i (pos/4096)) := ⟨small,nz,rfl⟩
  rcases w.classify own with prev | ⟨_,new,_⟩
  · have lower := (inv.valid prev).2.2.1
    have page : fileSize m i / 4096 = pos/4096 := by omega
    have gap := w.gap
    dsimp only at gap
    rw [page,prev.2.2] at gap
    have clear := gap (by omega) (by omega) nz (pos-fileSize m i) (by omega)
    rwa [show fileSize m i%4096 + (pos-fileSize m i) = pos%4096 by omega] at clear
  · exact w.zeroPage new _ (by omega) (.inl (by omega))

theorem WritePages.byte_spec (w : WritePages m m' i src off done) (inv : RamfsInvariants m) :
    (∀ pos < max (fileSize m i) (off + done), ramfsByte m' i pos =
      if pos < off then (if fileSize m i ≤ pos then 0 else ramfsByte m i pos)
      else if pos < off+done then ramReadByte m (src (pos-off)) else ramfsByte m i pos) ∧
    (∀ u, u ≠ i → ∀ pos < 8388608, ramfsByte m' u pos = ramfsByte m u pos) ∧
    RamfsInvariants m' := by
  refine ⟨?_,fun u ne _ lt => w.elsewhere inv lt (.inl ne),w.preserve inv⟩
  intro pos lt
  have cap := inv.size i
  have endBound := w.limit
  split
  · rename_i hp
    split
    · exact w.hole inv (by assumption) hp
    · exact w.elsewhere inv (by omega) (.inr (.inl ⟨hp,by omega⟩))
  · split
    · have hit : touches off done (pos/4096) := by unfold touches; omega
      have cp := w.copies.byte (pos-off) (by omega)
      rw [Nat.zero_add, Nat.add_sub_of_le (by omega)] at cp
      unfold ramfsByte
      dsimp only
      rw [ite_eq_right (w.installed _ hit)]
      exact cp
    · exact w.elsewhere inv (by omega) (.inr (.inr (by omega)))

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t depth : Nat} {root ret sp p : Word} {op : Routine}

structure Spill (r : KernelRun) (k : Nat) (root pc : Word) (op : Routine) (disp : Word) : Prop where
  dest : Reached r (k+9) root pc
  pos : reg (stage r (k+9)) 4 = reg (stage r (k+7)) 4 - op.locals.signExtend 64
  keep : ∀ j, j ≠ 4 → reg (stage r (k+9)) j = reg (stage r (k+7)) j
  flow : Flow r (k+7) (k+9) (StackPart (reg (stage r (k+7)) 4))
  stored : memLoad (r.state (k+9)).cpu.external (reg (stage r (k+7)) 4 - disp) 64 =
    reg (stage r k) 2

theorem spill_rd (o : Ordinary r) (s : Saved r k root ret .rd 1) :
    Spill r k root 0x203392 .rd 8 := by
  let sp := reg (stage r (k+7)) 4
  have a : Pushed r (k+7) root 0x20338e (sp-8) (reg (stage r (k+7)) 0) :=
    push o s.dest rfl s.stack.free.fst 0x50 (by unfold PushOpcode; decide)
      (by constructor; decide; decide; kernel_rfl)
  have f := pushFlow a (Nat.le_refl _)
  have cell := s.stack.free.fst
  have bound := sub8Bound cell
  have ar := fun j hj => a.regs j hj
  obtain ⟨b,after,_,_,regs,fl⟩ := Trap.store64Step o a.dest 0x48 (by decide)
    (.base 5 (.d8 0xd0)) (by decide) rfl rfl 2 (by constructor; decide; decide; kernel_rfl)
    (dst:=sp-8)
    (by change reg (stage r (k+8)) 5 + (0xd0#8).signExtend 64 = _
        unfold sp
        rw [ar 5 (by decide),s.frame,s.pos]
        simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
        exact congrArg (reg (stage r k) 4 + ·) (by decide))
    (f.cell cell).writable cell.hi
  have localFlow : Flow r (k+8) (k+9) (StackPart sp) := by
    apply fl.allow
    intro x hx
    have := cell.lo
    unfold StackPart
    dsimp only [sp] at *
    omega
  refine ⟨b,(regs 4).trans a.ptr,fun j hj => (regs j).trans (ar j hj),f.trans localFlow,?_⟩
  exact (memLoad_after_store_self after cell.hi (by decide) (by decide)).trans
    ((ar 2 (by decide)).trans (s.keep 2 (by decide) (by decide)))

theorem spill_wr (o : Ordinary r) (s : Saved r k root ret .wr 9) :
    Spill r k root 0x203485 .wr 56 := by
  let sp := reg (stage r (k+7)) 4
  have a : Changed r (k+7) root 0x203481 4 (sp - 72) :=
    subStack o s.dest 72 (by constructor; decide; decide; kernel_rfl)
  have f : Flow r (k+7) (k+8) (StackPart sp) := .plain a.still
  have cell : Cell (r.state (k+7)).cpu.external (sp-56) := by
    have c := s.stack.free.rest.rest.rest.rest.rest.rest.fst
    have eq : sp-8-8-8-8-8-8-8 = sp-56 := by
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)
    rw [←eq]; exact c
  have bound : (sp-56).toNat + 8 ≤ sp.toNat := by
    have top := cell.hi
    have lo := cell.lo
    rw [BitVec.toNat_sub] at top lo ⊢
    simp only [show (56 : Word).toNat = 56 from rfl] at top lo ⊢
    omega
  have ar := fun j hj => a.other j hj
  obtain ⟨b,after,_,_,regs,fl⟩ := Trap.store64Step o a.dest 0x48 (by decide)
    (.base 5 (.d8 0xa0)) (by decide) rfl rfl 2 (by constructor; decide; decide; kernel_rfl)
    (dst:=sp-56)
    (by change reg (stage r (k+8)) 5 + (0xa0#8).signExtend 64 = _
        unfold sp
        rw [ar 5 (by decide),s.frame,s.pos]
        simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
        exact congrArg (reg (stage r k) 4 + ·) (by decide))
    (f.cell cell).writable cell.hi
  have localFlow : Flow r (k+8) (k+9) (StackPart sp) := by
    apply fl.allow
    intro x hx
    have := cell.lo
    unfold StackPart
    dsimp only [sp] at *
    omega
  refine ⟨b,(regs 4).trans a.val,fun j hj => (regs j).trans (ar j hj),f.trans localFlow,?_⟩
  exact (memLoad_after_store_self after cell.hi (by decide) (by decide)).trans
    ((ar 2 (by decide)).trans (s.keep 2 (by decide) (by decide)))

theorem Spill.regs {pc disp : Word} (a : Spill r k root pc op disp)
    (s : Saved r k root ret op depth) (j : BitVec 5) (j4 : j ≠ 4) (j5 : j ≠ 5) :
    reg (stage r (k+9)) j = reg (stage r k) j :=
  (a.keep j j4).trans (s.keep j j4 j5)

theorem Spill.full {pc disp : Word} (a : Spill r k root pc op disp)
    (s : Saved r k root ret op depth) : Flow r k (k+9) (StackPart (reg (stage r k) 4)) :=
  s.flow.trans (a.flow.allow fun _ hx => ⟨hx.1,Nat.lt_of_lt_of_le hx.2 s.bound⟩)

theorem cmpLE (x y : Word) : condHolds 6 (cmpSpec x y) = decide (x.toNat ≤ y.toNat) := by
  have z := cmpSpec_ja x y
  rw [condHolds_7,← condHolds_6] at z
  have a := congrArg Bool.not z
  simp only [Bool.not_not] at a
  rw [a,Bool.eq_iff_iff]; simp

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l : Nat} {root ret off len : Word} {i : Slot}

private theorem readMin (o : Ordinary r) (h : Reached r k root 0x2033b1) :
    Changed r k root 0x2033b5 3
      (if cc (stage r k) 2 then reg (stage r k) 0 else reg (stage r k) 3) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h 0x2033b5
    (cmov_r64_r64_effect_step 0x2033b1 2 0x48 (by decide) 0xd8 rfl (cc (stage r k) 2))
    (cmov_r64_r64_effect_exact 0x2033b1 2 0x48 (by decide) 0xd8 rfl (cc (stage r k) 2))
    ⟨h.pc,rfl⟩ (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change edge o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

private theorem minWord (size off len : Word) (lt : off.toNat < size.toNat) :
    (if decide ((size-off).toNat < len.toNat) then size-off else len) =
      num (min len.toNat (size.toNat-off.toNat)) := by
  rw [sub_word_toNat (by omega)]
  apply BitVec.eq_of_toNat_eq
  unfold num
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := len.isLt; omega)]
  split
  · rw [sub_word_toNat (by omega)]
    simp only [decide_eq_true_eq] at *
    omega
  · simp only [Bool.not_eq_true,decide_eq_false_iff_not] at *
    omega

private theorem readZeroReturn (o : Ordinary r) (s : Saved r k root ret .rd 1)
    (low : ret.toNat < 2^32) (h : Reached r l root 0x203451)
    (flow : Flow r (k+7) l (StackPart (reg (stage r (k+7)) 4)))
    (pos : reg (stage r l) 4 = reg (stage r (k+7)) 4 - 8) (z : reg (stage r l) 3 = 0) :
    SyscallResult r k (l+9) root ret (reg (stage r k) 4) 0 (StackPart (reg (stage r k) 4)) := by
  have a : Changed r l root 0x203454 0 (reg (stage r l) 3) :=
    mov64RRStep o h 0x48 0xd8 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have done := s.finish o low a.dest (flow.trans (.plain a.still)) ((a.other 4 (by decide)).trans pos)
  rw [a.val,z] at done
  exact done

structure ReadLoopStart (r : KernelRun) (k : Nat) (root ret off len : Word) (i : Slot) : Prop where
  saved : Saved r k root ret .rd 1
  dest : Reached r (k+19) root 0x2033be
  flow : Flow r (k+7) (k+19) (StackPart (reg (stage r (k+7)) 4))
  ptr : reg (stage r (k+19)) 4 = reg (stage r (k+7)) 4 - 8
  bp : reg (stage r (k+19)) 5 = reg (stage r k) 4 - 8
  stride : reg (stage r (k+19)) 13 = num (8296*i.val)
  offset : reg (stage r (k+19)) 6 = off
  count : reg (stage r (k+19)) 3 = num (readLen (r.state k).cpu.external i off.toNat len.toNat)
  destWord : memLoad (r.state (k+19)).cpu.external (reg (stage r (k+7)) 4 - 8) 64 = reg (stage r k) 2

theorem ramfs_read_kernel_start (o : Ordinary r) (h : Entering r k root 0x203380 ret 7)
    (live : Resident (r.state k).cpu.external) (arg : lo (stage r k) 7 = BitVec.ofNat 32 i.val)
    (si : reg (stage r k) 6 = off) (cx : reg (stage r k) 1 = len) :
    if readLen (r.state k).cpu.external i off.toNat len.toNat = 0 then
      ∃ t, SyscallResult r k t root ret (reg (stage r k) 4) 0 (StackPart (reg (stage r k) 4))
    else ReadLoopStart r k root ret off len i := by
  have s := saveFrame (depth:=1) .rd o h
  have a := spill_rd o s
  have b : Changed r (k+9) root 0x203394 0 ((lo (stage r (k+9)) 7).setWidth 64) :=
    mov32RRStep o a.dest 0xf8 rfl (by constructor; decide; decide; kernel_rfl)
  have c : Changed r (k+10) root 0x20339b 13
      (BitVec.ofInt 64 ((reg (stage r (k+10)) 0).toInt * ((0x2068#32).signExtend 64).toInt)) :=
    imul64Imm32Step o b.dest 0x4c 0xe8 (by decide) rfl 0x2068
      (by constructor; decide; decide; kernel_rfl)
  have loc := inodeAt_val i
  have ib := i.isLt
  have idx : reg (stage r (k+11)) 13 = num (8296*i.val) := by
    unfold lo at arg
    rw [c.val,b.val,lo,a.regs s 7 (by decide) (by decide),arg,ofNat32_setWidth64 (by omega),inode_imul_stride]
  have full := (a.full s).trans (.plain (b.still.trans c.still))
  have sz : (inodeAt i+8).toNat = (inodeAt i).toNat+8 := Pipes.small_add (a:=inodeAt i) (i:=8) (by omega)
  have d : Changed r (k+11) root 0x2033a2 0 (sizeWord (r.state (k+11)).cpu.external i) :=
    Dispatch.load64Step o c.dest 0x49 (by decide) 0 (.base 13 (.d32 0x222ae8)) (by decide)
      rfl rfl (by constructor; decide; decide; kernel_rfl) (a:=inodeAt i+8)
      (by change reg (stage r (k+11)) 13 + num 0x222ae8 = inodeAt i + num 8
          rw [idx,inodeAt,num_add,num_add]; exact congrArg num (by omega))
      ((live.flow full).backed (by omega) (by omega))
  have ax : reg (stage r (k+12)) 0 = sizeWord (r.state k).cpu.external i :=
    d.val.trans (stackLoad full _ _ (by omega))
  have si12 : reg (stage r (k+12)) 6 = off := by
    rw [d.other 6 (by decide),c.other 6 (by decide),b.other 6 (by decide),
      a.regs s 6 (by decide) (by decide),si]
  obtain ⟨e,fe⟩ := sub64RR o d.dest 0x48 0xf0 (by decide) rfl
    (by constructor; decide; decide; kernel_rfl)
  have z : cc (stage r (k+13)) 6 = decide (fileSize (r.state k).cpu.external i ≤ off.toNat) := by
    rw [cc,fe,cmpLE]
    change decide ((reg (stage r (k+12)) 0).toNat ≤ (reg (stage r (k+12)) 6).toNat) = _
    rw [ax,si12]; rfl
  have f := cond32 o e.dest 6 0xa4 _ z (by constructor; decide; decide; kernel_rfl) (by decide)
  have first := (((b.still.trans c.still).trans d.still).trans e.still).trans f.still
  have keep (j : BitVec 5) (j0 : j ≠ 0) (j13 : j ≠ 13) :
      reg (stage r (k+14)) j = reg (stage r (k+9)) j := by
    rw [f.regs,e.other j j0,d.other j j0,c.other j j13,b.other j j0]
  by_cases eof : fileSize (r.state k).cpu.external i ≤ off.toNat
  · rw [decide_eq_true eof] at f
    rw [ite_eq_left (by unfold readLen; omega)]
    have g : Changed r (k+14) root 0x203451 3 0 :=
      xor32SelfStep o f.dest 0xdb rfl rfl (by constructor; decide; decide; kernel_rfl)
    exact ⟨_,readZeroReturn o s h.low g.dest (a.flow.trans (.plain (first.trans g.still)))
      ((g.other 4 (by decide)).trans ((keep 4 (by decide) (by decide)).trans a.pos)) g.val⟩
  rw [decide_eq_false eof] at f
  have g : Changed r (k+14) root 0x2033ae 3 (reg (stage r (k+14)) 1) :=
    mov64RRStep o f.dest 0x48 0xcb (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨u,fu⟩ := cmp64RRStep o g.dest 0x48 0xc8 (by decide) rfl
    (by constructor; decide; decide; kernel_rfl)
  have v := readMin o u.dest
  have cf : cc (stage r (k+16)) 2 =
      decide ((reg (stage r (k+15)) 0).toNat < (reg (stage r (k+15)) 1).toNat) := by
    rw [cc,fu,condHolds_2]; rfl
  have count : reg (stage r (k+17)) 3 = num (readLen (r.state k).cpu.external i off.toNat len.toNat) := by
    rw [v.val,cf,u.regs,u.regs,g.other 0 (by decide),g.other 1 (by decide),g.val,
      keep 1 (by decide) (by decide),a.regs s 1 (by decide) (by decide),cx,f.regs]
    have sub : reg (stage r (k+13)) 0 = reg (stage r (k+12)) 0 - reg (stage r (k+12)) 6 := e.val
    rw [sub,ax,si12]
    exact minWord _ _ _ (Nat.lt_of_not_le eof)
  obtain ⟨w,wz,_⟩ := test64SelfStep o v.dest 0x48 0xdb (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
  change cc _ 4 = decide (reg (stage r (k+17)) 3 = 0) at wz
  rw [count] at wz
  have last := cond32 o w.dest 4 0x93 _ wz (by constructor; decide; decide; kernel_rfl) (by decide)
  have st := ((((first.trans g.still).trans u.still).trans v.still).trans w.still).trans last.still
  have flow := a.flow.trans (.plain st)
  have keep2 (j : BitVec 5) (j3 : j ≠ 3) : reg (stage r (k+19)) j = reg (stage r (k+14)) j := by
    rw [last.regs,w.regs,v.other j j3,u.regs,g.other j j3]
  have pos := (keep2 4 (by decide)).trans ((keep 4 (by decide) (by decide)).trans a.pos)
  split
  · rename_i zero
    rw [zero,decide_eq_true (by rfl)] at last
    exact ⟨_,readZeroReturn o s h.low last.dest flow pos (by rw [last.regs,w.regs,count,zero]; rfl)⟩
  · rename_i ne
    have nz : num (readLen (r.state k).cpu.external i off.toNat len.toNat) ≠ 0 := by
      intro eq
      have bound : readLen (r.state k).cpu.external i off.toNat len.toNat < 2^64 :=
        Nat.lt_of_le_of_lt (Nat.min_le_left _ _) len.isLt
      have eq' := congrArg BitVec.toNat eq
      rw [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at eq'
      exact ne eq'
    rw [decide_eq_false nz] at last
    refine ⟨s,last.dest,flow,pos,?_,?_,?_,?_,?_⟩
    · rw [keep2 5 (by decide),keep 5 (by decide) (by decide),a.keep 5 (by decide),s.frame]
    · rw [keep2 13 (by decide),f.regs,e.other 13 (by decide),d.other 13 (by decide),idx]
    · rw [keep2 6 (by decide),f.regs,e.other 6 (by decide),si12]
    · rw [last.regs,w.regs,count]
    · exact (stillMemLoadEq st _ 64 s.stack.free.fst.hi).trans a.stored

theorem ramfs_read_kernel_eof (o : Ordinary r) (h : Entering r k root 0x203380 ret 7)
    (live : Resident (r.state k).cpu.external) (arg : lo (stage r k) 7 = BitVec.ofNat 32 i.val)
    (si : reg (stage r k) 6 = off) (eof : fileSize (r.state k).cpu.external i ≤ off.toNat) :
    ∃ t, SyscallResult r k t root ret (reg (stage r k) 4) 0 (StackPart (reg (stage r k) 4)) := by
  have result := ramfs_read_kernel_start o h live arg si rfl
  rw [ite_eq_left (by unfold readLen; omega)] at result
  exact result

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l : Nat} {root ret off len : Word}

def noSpace : Word := 0xffffffffffffffe4
def tooLarge (off len : Word) : Prop :=
  8388608 ≤ off.toNat ∨ 8388608-off.toNat < len.toNat

instance (off len : Word) : Decidable (tooLarge off len) := by unfold tooLarge; infer_instance

structure WriteLoopStart (r : KernelRun) (k : Nat) (root ret off len : Word) : Prop where
  saved : Saved r k root ret .wr 9
  dest : Reached r (k+20) root 0x2034b9
  flow : Flow r (k+7) (k+20) (StackPart (reg (stage r (k+7)) 4))
  ptr : reg (stage r (k+20)) 4 = reg (stage r (k+7)) 4 - 72
  bp : reg (stage r (k+20)) 5 = reg (stage r k) 4 - 8
  di : reg (stage r (k+20)) 7 = reg (stage r k) 7
  offset : reg (stage r (k+20)) 3 = off
  count : reg (stage r (k+20)) 14 = len
  srcWord : memLoad (r.state (k+20)).cpu.external (reg (stage r (k+7)) 4 - 56) 64 = reg (stage r k) 2

theorem ramfs_write_kernel_start (o : Ordinary r) (h : Entering r k root 0x203470 ret 15)
    (si : reg (stage r k) 6 = off) (cx : reg (stage r k) 1 = len) :
    if len = 0 then
      SyscallResult r k (k+21) root ret (reg (stage r k) 4) 0 (StackPart (reg (stage r k) 4))
    else if tooLarge off len then
      ∃ t, SyscallResult r k t root ret (reg (stage r k) 4) noSpace (StackPart (reg (stage r k) 4))
    else WriteLoopStart r k root ret off len := by
  have s := saveFrame (depth:=9) .wr o h
  have a := spill_wr o s
  obtain ⟨b,z,_⟩ := test64SelfStep o a.dest 0x48 0xc9 (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
  change cc _ 4 = decide (reg (stage r (k+9)) 1 = 0) at z
  rw [a.regs s 1 (by decide) (by decide),cx] at z
  have c := cond32 o b.dest 4 0x2df _ z (by constructor; decide; decide; kernel_rfl) (by decide)
  have first := b.still.trans c.still
  have k2 := fun j => (c.regs j).trans (b.regs j)
  split
  · rename_i zero
    rw [decide_eq_true zero] at c
    have d : Changed r (k+11) root 0x20376f 0 0 :=
      xor32SelfStep o c.dest 0xc0 rfl rfl (by constructor; decide; decide; kernel_rfl)
    have e := jump8 o d.dest 0x1e (by constructor; decide; decide; kernel_rfl) (by decide)
    have endAt := s.finish o h.low e.dest
      (a.flow.trans (.plain ((first.trans d.still).trans e.still)))
      ((e.regs 4).trans ((d.other 4 (by decide)).trans ((k2 4).trans a.pos)))
    rw [e.regs,d.val] at endAt
    exact endAt
  rename_i nz
  rw [decide_eq_false nz] at c
  have d : Changed r (k+11) root 0x203491 3 (reg (stage r (k+11)) 6) :=
    mov64RRStep o c.dest 0x48 0xf3 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have e : Changed r (k+12) root 0x203498 0 noSpace :=
    Trap.mov64Imm32Step o d.dest 0x48 0xc0 (by decide) rfl rfl 0xffffffe4
      (by constructor; decide; decide; kernel_rfl)
  obtain ⟨f,ff⟩ := cmp64Imm32Step o e.dest 0x48 0xfe 0x7fffff (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
  have ja : cc (stage r (k+14)) 7 = decide (8388607 < off.toNat) := by
    rw [cc,ff,cmpSpec_ja]
    change decide (8388607 < (reg (stage r (k+13)) 6).toNat) = _
    rw [e.other 6 (by decide),d.other 6 (by decide),k2,a.regs s 6 (by decide) (by decide),si]
  have g := cond32 o f.dest 7 0x2ea _ ja (by constructor; decide; decide; kernel_rfl) (by decide)
  have second := (((first.trans d.still).trans e.still).trans f.still).trans g.still
  have keep (j : BitVec 5) (j0 : j ≠ 0) (j3 : j ≠ 3) :
      reg (stage r (k+15)) j = reg (stage r (k+9)) j := by
    rw [g.regs,f.regs,e.other j j0,d.other j j3,k2]
  have ax : reg (stage r (k+15)) 0 = noSpace := by rw [g.regs,f.regs,e.val]
  have pos := (keep 4 (by decide) (by decide)).trans a.pos
  by_cases high : 8388607 < off.toNat
  · rw [decide_eq_true high] at g
    rw [ite_eq_left (by unfold tooLarge; omega)]
    have done := s.finish o h.low g.dest (a.flow.trans (.plain second)) pos
    rw [ax] at done
    exact ⟨_,done⟩
  rw [decide_eq_false high] at g
  have bx : reg (stage r (k+15)) 3 = off := by
    rw [g.regs,f.regs,e.other 3 (by decide),d.val,k2,a.regs s 6 (by decide) (by decide),si]
  have u : Changed r (k+15) root 0x2034a8 14 (reg (stage r (k+15)) 1) :=
    mov64RRStep o g.dest 0x49 0xce (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have v : Changed r (k+16) root 0x2034ad 1 0x800000 :=
    mov32Imm32Step o u.dest 0xb9 (by unfold MovImmOpcode; decide) 0x800000
      (by constructor; decide; decide; kernel_rfl)
  obtain ⟨w,_⟩ := sub64RR o v.dest 0x48 0xd9 (by decide) rfl
    (by constructor; decide; decide; kernel_rfl)
  obtain ⟨x,fx⟩ := cmp64RRStep o w.dest 0x4c 0xf1 (by decide) rfl
    (by constructor; decide; decide; kernel_rfl)
  have rem : reg (stage r (k+18)) 1 = 0x800000 - off := by
    have sub : reg (stage r (k+18)) 1 = reg (stage r (k+17)) 1 - reg (stage r (k+17)) 3 := w.val
    rw [sub,v.val,v.other 3 (by decide),u.other 3 (by decide),bx]
  have size : reg (stage r (k+18)) 14 = len := by
    rw [w.other 14 (by decide),v.other 14 (by decide),u.val,keep 1 (by decide) (by decide),
      a.regs s 1 (by decide) (by decide),cx]
  have jb : cc (stage r (k+19)) 2 = decide (8388608-off.toNat < len.toNat) := by
    rw [cc,fx,condHolds_2]
    change decide ((reg (stage r (k+18)) 1).toNat < (reg (stage r (k+18)) 14).toNat) = _
    rw [rem,size,sub_word_toNat (by change off.toNat ≤ 8388608; omega)]; rfl
  have last := cond32 o x.dest 2 0x2d6 _ jb (by constructor; decide; decide; kernel_rfl) (by decide)
  have st := ((((second.trans u.still).trans v.still).trans w.still).trans x.still).trans last.still
  have fin (j : BitVec 5) (j1 : j ≠ 1) (j14 : j ≠ 14) :
      reg (stage r (k+20)) j = reg (stage r (k+15)) j := by
    rw [last.regs,x.regs,w.other j j1,v.other j j1,u.other j j14]
  have ptr := (fin 4 (by decide) (by decide)).trans pos
  split
  · rename_i big
    rw [decide_eq_true (by unfold tooLarge at big; omega)] at last
    have done := s.finish o h.low last.dest (a.flow.trans (.plain st)) ptr
    rw [fin 0 (by decide) (by decide),ax] at done
    exact ⟨_,done⟩
  · rename_i fits
    rw [decide_eq_false (fun lt => fits (.inr lt))] at last
    refine ⟨s,last.dest,a.flow.trans (.plain st),ptr,?_,?_,?_,?_,?_⟩
    · rw [fin 5 (by decide) (by decide),keep 5 (by decide) (by decide),a.keep 5 (by decide),s.frame]
    · rw [fin 7 (by decide) (by decide),keep 7 (by decide) (by decide),a.regs s 7 (by decide) (by decide)]
    · rw [fin 3 (by decide) (by decide),bx]
    · rw [last.regs,x.regs,size]
    · apply Eq.trans _ a.stored
      apply stillMemLoadEq st
      have cell := s.stack.free.rest.rest.rest.rest.rest.rest.fst
      have eq : reg (stage r (k+7)) 4-8-8-8-8-8-8-8 = reg (stage r (k+7)) 4-56 := by
        simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
        exact congrArg (reg (stage r (k+7)) 4 + ·) (by decide)
      rw [←eq]
      exact cell.hi

theorem ramfs_write_kernel_zero (o : Ordinary r) (h : Entering r k root 0x203470 ret 15)
    (empty : reg (stage r k) 1 = 0) :
    SyscallResult r k (k+21) root ret (reg (stage r k) 4) 0 (StackPart (reg (stage r k) 4)) := by
  have result := ramfs_write_kernel_start o h rfl empty
  rw [ite_eq_left rfl] at result
  exact result

theorem ramfs_write_kernel_oversize (o : Ordinary r) (h : Entering r k root 0x203470 ret 15)
    (si : reg (stage r k) 6 = off) (cx : reg (stage r k) 1 = len) (nz : len ≠ 0) (big : tooLarge off len) :
    ∃ t, SyscallResult r k t root ret (reg (stage r k) 4) noSpace (StackPart (reg (stage r k) 4)) := by
  have result := ramfs_write_kernel_start o h si cx
  rw [ite_eq_right nz,ite_eq_left big] at result
  exact result

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l n pos : Nat} {root p : Word} {m : Ram}

private theorem wordValue {n : Nat} (h : n < 2^64) : (num n).toNat = n := by
  rw [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

private theorem numSub {a b : Nat} (small : a < 2^64) (le : b ≤ a) :
    num a - num b = num (a-b) := by
  apply BitVec.eq_of_toNat_eq
  rw [sub_word_toNat (by rw [wordValue small,wordValue (by omega)]; exact le),
    wordValue small,wordValue (by omega),wordValue (by omega)]

private theorem numShl (x shift : Nat) (small : x < 2^64) :
    num x <<< shift = num (x*2^shift) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,wordValue small,Nat.shiftLeft_eq]
  rfl

private theorem numShr (x shift : Nat) (small : x < 2^64) :
    num x >>> shift = num (x/2^shift) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,wordValue small,Nat.shiftRight_eq_div_pow,
    wordValue (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) small)]

private theorem pageOffset (x : Nat) (small : x < 2^32) :
    (((num x).setWidth 32 &&& 4095).setWidth 64) = num (x%4096) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_and,BitVec.toNat_setWidth,wordValue (by omega),
    Nat.mod_eq_of_lt small,show (4095 : BitVec 32).toNat = 2^12-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  rfl

private theorem maskOffset (o : Ordinary r) (h : Reached r k root 0x203411) :
    Changed r k root 0x203416 0 ((lo (stage r k) 0 &&& 4095).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x203416
    (and_eax_imm32_effect_step 0x203411 4095)
    (and_eax_imm32_effect_exact 0x203411 4095)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem add64 (o : Ordinary r) (h : Reached r k root p)
    (rex modrm : UInt8) (hr : RexWPrefix rex.toBitVec) (hm : modrmMod modrm = 3)
    (part : Slice p [rex,0x01,modrm]) :
    let dst := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    let src := gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)
    Changed r k root (p+3) dst (reg (stage r k) dst + reg (stage r k) src) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+3)
    (add_r64_r64_effect_step p rex modrm hr hm)
    (add_r64_r64_effect_exact p rex modrm hr hm) h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _,.flags,.rip]; simp; exact ne) rfl

private theorem cmov64 (o : Ordinary r) (h : Reached r k root p)
    (cond : BitVec 4) (rex modrm : UInt8) (hr : RexWPrefix rex.toBitVec) (hm : modrmMod modrm = 3)
    (part : Slice p [rex,0x0f,cmovOpcode cond,modrm]) :
    let dst := gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)
    let src := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    Changed r k root (p+4) dst (if cc (stage r k) cond then reg (stage r k) src else reg (stage r k) dst) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+4)
    (cmov_r64_r64_effect_step p cond rex hr modrm hm (cc (stage r k) cond))
    (cmov_r64_r64_effect_exact p cond rex hr modrm hm (cc (stage r k) cond)) ⟨h.pc,rfl⟩ part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _,.rip]; simp; exact ne) rfl

private theorem blockShift (o : Ordinary r) (h : Reached r k root 0x2033d2) :
    Changed r k root 0x2033d6 1 (reg (stage r k) 1 <<< 12) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x2033d6
    (shl_r64_imm8_effect_step 0x2033d2 0x48 0xe1 12 (by decide) rfl rfl)
    (shl_r64_imm8_effect_exact 0x2033d2 0x48 0xe1 12 (by decide) rfl rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem poolBase (o : Ordinary r) (h : Reached r k root 0x2033d6)
    (rd : Backed (r.state k).cpu.external 0x20d000 8) :
    Changed r k root 0x2033dd 1 (reg (stage r k) 1 + pool (r.state k).cpu.external) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x2033dd
    (add_r64_m64_effect_step_data 0x2033d6 0x48 (by decide) 1 (.rip 0x9c23) (by decide) rfl rfl)
    (add_r64_m64_effect_exact_data 0x2033d6 0x48 (by decide) 1 (.rip 0x9c23) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ (by constructor; decide; decide; kernel_rfl) rfl rfl
  have val : reg t 1 = reg (stage r k) 1 + memLoad (stage r k).external 0x20d000 64 := e.writes
  rw [Backed.load (n:=64) rd,stage_ram] at val
  exact Fetched.change step o val fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem directBase (o : Ordinary r) (h : Reached r k root 0x2033e4) :
    Changed r k root 0x2033ee 6 Direct.directOffset := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x2033ee
    (mov_r64_imm64_effect_step 0x2033e4 0x48 0xbe (by decide)
      (by unfold MovImmOpcode; decide) 0xffff800000000000)
    (mov_r64_imm64_effect_exact 0x2033e4 0x48 0xbe (by decide)
      (by unfold MovImmOpcode; decide) 0xffff800000000000)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l n d off : Nat} {root sp dst : Word} {i : Slot}

def readRegs : List (BitVec 5) := [3,4,5,13,14,15]

structure ReadCursor (r : KernelRun) (l : Nat) (root sp dst : Word)
    (i : Slot) (off n d : Nat) : Prop where
  pc : Reached r l root 0x20340b
  ptr : reg (stage r l) 4 = sp
  bp : reg (stage r l) 5 + (0xd0#8).signExtend 64 = sp
  args : Contains (r.state l).cpu.external sp dst
  room : Space (r.state l).cpu.external sp 2
  stride : reg (stage r l) 13 = num (8296*i.val)
  count : reg (stage r l) 3 = num n
  offset : reg (stage r l) 15 = num off
  done : reg (stage r l) 14 = num d

private theorem prepareCount (o : Ordinary r) (s : ReadCursor r l root sp dst i off n d)
    (lt : d < n) (bound : off+n ≤ 8388608) :
    Reached r (l+10) root 0x20342f ∧ Still r l (l+10) ∧
    (∀ j, j ∈ readRegs → reg (stage r (l+10)) j = reg (stage r l) j) ∧
    reg (stage r (l+10)) 0 = num ((off+d)%4096) ∧
    reg (stage r (l+10)) 1 = num ((off+d)/4096) ∧
    reg (stage r (l+10)) 12 = num (chunk (off+d) (n-d)) := by
  have a : Changed r l root 0x20340f 1 (reg (stage r l) 14 + (reg (stage r l) 15 <<< 0) + 0) :=
    lea64Step o s.pc 0x4b (by decide) 1 (.sib 14 (some 15) 0 .none) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have ax : reg (stage r (l+1)) 1 = num (off+d) := by
    rw [a.val,s.done,s.offset]; simp [num_add,Nat.add_comm]
  have b : Changed r (l+1) root 0x203411 0 ((lo (stage r (l+1)) 1).setWidth 64) :=
    mov32RRStep o a.dest 0xc8 rfl (by constructor; decide; decide; kernel_rfl)
  have c := maskOffset o b.dest
  have pos : reg (stage r (l+3)) 0 = num ((off+d)%4096) := by
    rw [c.val,lo,b.val,lo_of_setWidth64,lo,ax,pageOffset _ (by omega)]
  have e : Changed r (l+3) root 0x20341b 2 (num 4096) :=
    mov32Imm32Step o c.dest 0xba (by unfold MovImmOpcode; decide) 4096 (by constructor; decide; decide; kernel_rfl)
  obtain ⟨f,_⟩ := sub64RR o e.dest 0x48 0xc2 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have rem : reg (stage r (l+5)) 2 = num (4096-(off+d)%4096) := by
    change reg (stage r (l+5)) 2 = _
    have ht : reg (stage r (l+5)) 2 = reg (stage r (l+4)) 2 - reg (stage r (l+4)) 0 := f.val
    rw [ht,e.val,e.other 0 (by decide),pos,numSub (by decide) (by omega)]
  have g : Changed r (l+5) root 0x203421 12 (reg (stage r (l+5)) 3) :=
    mov64RRStep o f.dest 0x49 0xdc (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨h,_⟩ := sub64RR o g.dest 0x4d 0xf4 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have keep (j : BitVec 5) (j0 : j ≠ 0) (j1 : j ≠ 1) (j2 : j ≠ 2) :
      reg (stage r (l+5)) j = reg (stage r l) j := by
    rw [f.other j j2,e.other j j2,c.other j j0,b.other j j0,a.other j j1]
  have remaining : reg (stage r (l+7)) 12 = num (n-d) := by
    have ht : reg (stage r (l+7)) 12 = reg (stage r (l+6)) 12 - reg (stage r (l+6)) 14 := h.val
    rw [ht,g.val,keep 3 (by decide) (by decide) (by decide),s.count,g.other 14 (by decide),
      keep 14 (by decide) (by decide) (by decide),s.done,numSub (by omega) (by omega)]
  obtain ⟨u,uf⟩ := cmp64RRStep o h.dest 0x4c 0xe2 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have v : Changed r (l+8) root 0x20342b 12
      (if cc (stage r (l+8)) 2 then reg (stage r (l+8)) 2 else reg (stage r (l+8)) 12) :=
    cmov64 o u.dest 2 0x4c 0xe2 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have p2 : reg (stage r (l+7)) 2 = num (4096-(off+d)%4096) := by
    rw [h.other 2 (by decide),g.other 2 (by decide),rem]
  have cf : cc (stage r (l+8)) 2 = decide (4096-(off+d)%4096 < n-d) := by
    rw [cc,uf,condHolds_2]
    change decide ((reg (stage r (l+7)) 2).toNat < (reg (stage r (l+7)) 12).toNat) = _
    rw [remaining,p2,wordValue (by omega),wordValue (by omega)]
  have w : Changed r (l+9) root 0x20342f 1 (reg (stage r (l+9)) 1 >>> 12) :=
    (Trap.shr64Imm8Step o v.dest 0x48 0xe9 12 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)).1
  refine ⟨w.dest,((((((((a.still.trans b.still).trans c.still).trans e.still).trans f.still).trans
    g.still).trans h.still).trans u.still).trans v.still).trans w.still,?_,?_,?_,?_⟩
  · intro j hj
    simp [readRegs] at hj
    have j12 : j ≠ 12 := by rcases hj with h|h|h|h|h|h <;> rw [h] <;> decide
    have j1 : j ≠ 1 := by rcases hj with h|h|h|h|h|h <;> rw [h] <;> decide
    rw [w.other j j1,v.other j j12,u.regs,h.other j j12,g.other j j12,keep j _ j1 _]
    all_goals rcases hj with j|j|j|j|j|j <;> rw [j] <;> decide
  · rw [w.other 0 (by decide),v.other 0 (by decide),u.regs,h.other 0 (by decide),
      g.other 0 (by decide),f.other 0 (by decide),e.other 0 (by decide),pos]
  · rw [w.val,v.other 1 (by decide),u.regs,h.other 1 (by decide),g.other 1 (by decide),
      f.other 1 (by decide),e.other 1 (by decide),c.other 1 (by decide),b.other 1 (by decide),
      ax,numShr _ _ (by omega)]
  · rw [w.other 12 (by decide),v.val,cf,u.regs,u.regs,remaining,p2,chunk]
    split <;> simp at * <;> exact congrArg num (by omega)
end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l n d off t b : Nat} {root sp base : Word} {i : Slot}

def ReadMask (sp : Word) (d n : Nat) (x : Word) : Prop :=
  StackPart sp x ∨ 0x629980 + d ≤ x.toNat ∧ x.toNat < 0x629980 + n

structure KernelBuffer where
  base : Word
  low : 0x629980 ≤ base.toNat
  high : base.toNat + 8388608 ≤ 0x1200000

def KernelBuffer.byte (io : KernelBuffer) (j : Nat) : Word := io.base + num j

def syscallBuffer : KernelBuffer := ⟨0x629980,by decide,by decide⟩

def BufferMask (io : KernelBuffer) (sp : Word) (d n : Nat) (x : Word) : Prop :=
  StackPart sp x ∨ io.base.toNat + d ≤ x.toNat ∧ x.toNat < io.base.toNat + n

variable {io : KernelBuffer}

theorem readLoad (f : Flow r k l (BufferMask io base d n)) (a : Word) (bits : Nat)
    (low : a.toNat + bits/8 ≤ 0x629300) :
    memLoad (r.state l).cpu.external a bits = memLoad (r.state k).cpu.external a bits := by
  have := io.low
  have := io.high
  apply flowMemLoadEq f a bits (by omega)
  intro j hj hx
  have := Pipes.small_add (a:=a) (i:=j) (by omega)
  unfold BufferMask StackPart at hx
  omega

structure PagePrepared (io : KernelBuffer) (r : KernelRun) (l : Nat) (root sp : Word) (b pos d t : Nat) : Prop where
  pc : Reached r l root (if b = 0 then 0x203443 else 0x2033d0)
  ptr : reg (stage r l) 4 = sp
  room : Space (r.state l).cpu.external sp 2
  ax : reg (stage r l) 0 = num (pos%4096)
  cx : reg (stage r l) 1 = num b
  di : reg (stage r l) 7 = io.byte d
  cx12 : reg (stage r l) 12 = num t

theorem read_prepare (o : Ordinary r) (s : ReadCursor r l root sp io.base i off n d)
    (lt : d < n) (bound : off+n ≤ 8388608) (f : Flow r k l (BufferMask io base 0 n))
    (live : Resident (r.state k).cpu.external) :
    PagePrepared io r (l+15) root sp (blockNo (r.state k).cpu.external i ((off+d)/4096))
      (off+d) d (chunk (off+d) (n-d)) ∧ Still r l (l+15) ∧
    (∀ j, j ∈ readRegs → reg (stage r (l+15)) j = reg (stage r l) j) := by
  obtain ⟨h,st,keep,ax,cx,cnt⟩ := prepareCount o s lt bound
  have pre := f.trans (.plain st)
  have ib := i.isLt
  have loc := inodeAt_val i
  let a := inodeAt i + num (104 + 4*((off+d)/4096))
  have ha : a.toNat = (inodeAt i).toNat + (104 + 4*((off+d)/4096)) :=
    Pipes.small_add (by omega)
  have sub : Changed r (l+10) root 0x203437 1
      (num (ramReadU32 (r.state (l+10)).cpu.external a).toNat) :=
    loadField o h 1 (.sib 13 (some 1) 2 (.d32 0x222b48)) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
      (by change reg (stage r (l+10)) 13 + (reg (stage r (l+10)) 1 <<< 2) + num 0x222b48 = a
          rw [keep 13 (by decide),s.stride,cx,numShl _ _ (by omega)]
          unfold a inodeAt
          rw [num_add,num_add,num_add]
          exact congrArg num (by omega)) ((live.flow pre).backed (by omega) (by omega))
  let v := memLoad (r.state k).cpu.external a 32
  have v32 : v.toNat < 2^32 := v.isLt
  have val : reg (stage r (l+11)) 1 = v.setWidth 64 := by
    rw [sub.val,num_word_eq_memLoad32,readLoad pre _ _ (by omega)]
  have st1 := st.trans sub.still
  have back := (Flow.plain (P:=fun _ => False) st1).cell s.args.toCell
  have u : Changed r (l+11) root 0x20343b 2 (memLoad (r.state (l+11)).cpu.external sp 64) :=
    Dispatch.load64Step o sub.dest 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
      (by change reg (stage r (l+11)) 5 + (0xd0#8).signExtend 64 = sp
          rw [sub.other 5 (by decide),keep 5 (by decide),s.bp]) back.writable.toBacked
  have dest : reg (stage r (l+12)) 2 = io.base := by
    rw [u.val,stillMemLoadEq st1 _ _ s.args.hi,s.args.value]
  have w : Changed r (l+12) root 0x20343f 7 (reg (stage r (l+12)) 2 +
      (reg (stage r (l+12)) 14 <<< 0) + 0) :=
    lea64Step o u.dest 0x4a (by decide) 7 (.sib 2 (some 14) 0 .none) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨x,z⟩ := test32SelfStep o w.dest 0xc9 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have flag : cc (stage r (l+14)) 5 = !(decide (v.toNat = 0)) := by
    change cc _ 4 = decide (lo (stage r (l+13)) 1 = 0) at z
    rw [cc,condHolds_5,←condHolds_4,←cc,z,lo,w.other 1 (by decide),u.other 1 (by decide),
      val,lo_of_setWidth64]
    simp
    exact ⟨fun eq => by rw [eq]; rfl,fun eq => BitVec.eq_of_toNat_eq eq⟩
  have y := cond8 o x.dest 5 0x8d _ flag (by constructor; decide; decide; kernel_rfl) (by decide)
  have steps := (((st1.trans u.still).trans w.still).trans x.still).trans y.still
  have keep2 (j : BitVec 5) (j1 : j ≠ 1) (j2 : j ≠ 2) (j7 : j ≠ 7) :
      reg (stage r (l+15)) j = reg (stage r (l+10)) j := by
    rw [y.regs,x.regs,w.other j j7,u.other j j2,sub.other j j1]
  refine ⟨⟨?_,(keep2 4 (by decide) (by decide) (by decide)).trans ((keep 4 (by decide)).trans s.ptr),
    flowSpace (.plain (P:=fun _ => False) steps) s.room,
    (keep2 0 (by decide) (by decide) (by decide)).trans ax,?_,?_,
    (keep2 12 (by decide) (by decide) (by decide)).trans cnt⟩,steps,?_⟩
  · change Reached _ _ _ (if v.toNat = 0 then _ else _)
    split
    · rename_i h0; rw [decide_eq_true h0] at y; exact y.dest
    · rename_i hn; rw [decide_eq_false hn] at y; exact y.dest
  · rw [y.regs,x.regs,w.other 1 (by decide),u.other 1 (by decide),val]
    change v.setWidth 64 = num v.toNat
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,wordValue (by omega),Nat.mod_eq_of_lt (by omega)]
  · rw [y.regs,x.regs,w.val,dest,u.other 14 (by decide),sub.other 14 (by decide),
      keep 14 (by decide),s.done]; simp [KernelBuffer.byte,num]
  · intro j hj
    refine (keep2 j ?_ ?_ ?_).trans (keep j hj)
    all_goals simp [readRegs] at hj; rcases hj with h|h|h|h|h|h <;> rw [h] <;> decide

end Ramfs

namespace Ramfs
variable {io : KernelBuffer}
variable {r : KernelRun} {k l n d t pos b : Nat} {root sp : Word} {m : Ram}

def readSaved := (12 : BitVec 5) :: readRegs

structure PageResult (io : KernelBuffer) (r : KernelRun) (k l : Nat) (root sp : Word)
    (d t : Nat) (data : Nat → UInt8) : Prop where
  pc : Reached r l root 0x203403
  flow : Flow r k l (BufferMask io sp d (d+t))
  keep : ∀ j, j ∈ readSaved → reg (stage r l) j = reg (stage r k) j
  bytes : ∀ j < t, (r.state l).cpu.external[io.byte (d+j)]? = some (data j)

private theorem byteOff (d j : Nat) :
    io.byte d + num j = io.byte (d+j) := by
  change io.base + num d + num j = io.base + num (d+j)
  rw [BitVec.add_assoc,num_add]

private theorem byteLoc {d : Nat} (h : d < 8388608) :
    (io.byte d).toNat = io.base.toNat+d := by
  exact Pipes.small_add (a:=io.base) (i:=d) (by have := io.high; omega)

private theorem bufferArea (a : Clearable m io.base n) (pos : 0 < t) (le : d+t ≤ n)
    (cap : n ≤ 8388608) : Clearable m (io.byte d) t := by
  have := io.low
  have := io.high
  have := byteLoc (io:=io) (d:=d) (by omega)
  refine ⟨by omega,by omega,fun j hj => ?_⟩
  rw [byteOff]
  exact a.live (d+j) (by omega)

private theorem savedCallee (j : BitVec 5) (hj : j ∈ readSaved) : callee j := by
  simp [readSaved,readRegs] at hj
  rcases hj with h|h|h|h|h|h|h <;> rw [h] <;> decide

theorem read_hole (o : Ordinary r) (p : PagePrepared io r k root sp 0 pos d t)
    (area : Clearable (r.state k).cpu.external io.base n) (positive : 0 < t)
    (le : d+t ≤ n) (cap : n ≤ 8388608) :
    ∃ l, PageResult io r k l root sp d t (fun _ => 0) := by
  have := io.low
  have := io.high
  have h : Reached r k root 0x203443 := p.pc
  have a : Changed r k root 0x203445 6 0 := xor32SelfStep o h 0xf6 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have c : Changed r (k+1) root 0x203448 2 (reg (stage r (k+1)) 12) :=
    mov64RRStep o a.dest 0x4c 0xe2 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have st := a.still.trans c.still
  have pre : Flow r k (k+2) (StackPart sp) := .plain st
  have room := flowSpace pre p.room
  have ptr : reg (stage r (k+2)) 4 = sp := by rw [c.other 4 (by decide),a.other 4 (by decide),p.ptr]
  have pushed : Pushed r (k+2) root 0x206ef0 (sp-8) 0x20344d :=
    call o c.dest (by rw [ptr]) room.fst 0x3aa3 (by constructor; decide; decide; kernel_rfl) (by decide)
  have bd := sub8Bound room.fst
  have front := pre.trans (.push pushed bd)
  have ent : Entering r (k+3) root 0x206ef0 0x20344d 1 :=
    ⟨pushed.dest,.start (by rw [pushed.ptr]; exact room.rest.move (fun _ x => pushed.keep x))
      (by rw [pushed.ptr]; exact ⟨pushed.keep pushed.entry,pushed.top⟩),by decide⟩
  have loc := byteLoc (io:=io) (d:=d) (by omega)
  obtain ⟨l,done,bytes⟩ := memset_zero o ent ((bufferArea area positive le cap).flow front) positive
    (by rw [pushed.regs 7 (by decide),c.other 7 (by decide),a.other 7 (by decide),p.di])
    (by rw [pushed.regs 6 (by decide),c.other 6 (by decide),a.val]; rfl)
    (by rw [pushed.regs 2 (by decide),c.val,a.other 12 (by decide),p.cx12])
    (.inl (by omega))
  have jmp := jump8 o done.dest 0xb4 (by constructor; decide; decide; kernel_rfl) (by decide)
  have endflow : Flow r l (l+1) (BufferMask io sp d (d+t)) := .plain jmp.still
  refine ⟨l+1,jmp.dest,((front.allow fun _ hx => .inl hx).trans
    (done.flow.allow ?_)).trans endflow,?_,?_⟩
  · intro x hx
    rw [pushed.ptr] at hx
    unfold StackPart RangeMask at hx
    unfold BufferMask StackPart
    omega
  · intro j hj
    rw [jmp.regs]
    by_cases j4 : j = 4
    · rw [j4,done.rsp,pushed.ptr,BitVec.sub_add_cancel,p.ptr]
    have j6 : j ≠ 6 := by intro h6; rw [h6] at hj; exact (by decide : (6:BitVec 5) ∉ readSaved) hj
    have j2 : j ≠ 2 := by intro h2; rw [h2] at hj; exact (by decide : (2:BitVec 5) ∉ readSaved) hj
    rw [done.callee j (savedCallee j hj) j4,pushed.regs j j4,c.other j j2,a.other j j6]
  · intro j hj
    have x := bytes j hj
    rw [byteOff] at x
    rw [jmp.still.frame _ (by rw [byteLoc (io:=io) (by omega)]; omega)]
    exact x

end Ramfs

namespace Ramfs
variable {io : KernelBuffer}
variable {r : KernelRun} {k l n d t pos b : Nat} {root sp base : Word} {m : Ram}

structure ReadPool (m : Ram) : Prop where
  boot : Backed m 0x20d000 8
  pages : ∀ b, b ≠ 0 → b ≤ capacity m → ∀ j < 4096,
    2^32 ≤ (blockAddr m b j).toNat ∧ (blockAddr m b j).toNat < 2^38 ∧
    (m[blockAddr m b j]?).isSome

def pageSrc (m : Ram) (b pos j : Nat) := blockAddr m b (pos%4096+j)
def pageDst (io : KernelBuffer) (d j : Nat) := io.byte (d+j)

private theorem blockPlus (m : Ram) (b u v : Nat) :
    blockAddr m b u + num v = blockAddr m b (u+v) := by
  rw [blockAddr,blockAddr,BitVec.add_assoc,num_add,Nat.add_assoc]

private theorem pageBatch (p : ReadPool m) (nz : b ≠ 0) (ok : b ≤ capacity m)
    (buf : Clearable m io.base n) (sub : d+t ≤ n) (cap : n ≤ 8388608)
    (fit : pos%4096+t ≤ 4096) :
    Direct.BufferBatch m (pageSrc m b pos) (pageDst io d) t := by
  have := io.low
  have := io.high
  have src (i : Nat) (hi : i < t) := p.pages b nz ok (pos%4096+i) (by omega)
  have addr (i : Nat) (hi : i < t) : (pageDst io d i).toNat = io.base.toNat+(d+i) :=
    byteLoc (io:=io) (by omega)
  refine ⟨⟨fun i hi => .inr ⟨(src i hi).1,(src i hi).2.1⟩,fun i hi => (src i hi).2.2,?_⟩,
    ⟨fun i hi => .inl (by have := addr i hi; omega),fun i hi => buf.live (d+i) (by omega),?_⟩,?_,?_⟩
  · intro i hi
    have z := (src 0 (by omega)).1
    have l := (src i hi).1
    unfold Direct.virtualAt pageSrc
    rw [ite_eq_right (by intro lt; omega),ite_eq_right (by intro lt; omega),Nat.add_zero,
      BitVec.add_assoc,BitVec.add_comm Direct.directOffset,←BitVec.add_assoc,blockPlus]
  · intro i hi
    have z := addr 0 (by omega)
    have l := addr i hi
    unfold Direct.virtualAt
    rw [ite_eq_left (by omega),ite_eq_left (by omega),pageDst,pageDst,Nat.add_zero,byteOff]
  · intro i hi j hj eq
    have l : 2^32 ≤ (pageSrc m b pos i).toNat := (src i hi).1
    rw [eq,addr j hj] at l
    omega
  · intro i hi j hj eq
    have a := addr i hi
    rw [eq,addr j hj] at a
    omega

private theorem readMap (f : Flow r k l (BufferMask io base 0 n)) (bd : base.toNat ≤ 0x1600000)
    (cap : n ≤ 8388608) (map : Direct.Mapped r k root) : Direct.Mapped r l root := by
  have := io.low
  have := io.high
  apply f.mapped map
  intro x hit hx
  have low : 0x1a00000 ≤ x.toNat := hit.1
  unfold BufferMask StackPart at hx
  omega

private theorem bootLoad (f : Flow r k l (BufferMask io base 0 n)) (p : ReadPool (r.state k).cpu.external) :
    Backed (r.state l).cpu.external 0x20d000 8 := by
  refine ⟨p.boot.lo,p.boot.hi,fun j hj => f.live _ (.inl ?_) (p.boot.live j hj)⟩
  rw [Pipes.small_add (by change 0x20d000+j < 0x1600000; omega)]
  change 0x20d000+j < 0x1600000
  omega

private theorem decBlock (b : Nat) (nz : b ≠ 0) (small : b < 2^32) :
    ((num b).setWidth 32 - 1).setWidth 64 = num (b-1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_sub,BitVec.toNat_setWidth,
    wordValue (by omega),wordValue (by omega),Nat.mod_eq_of_lt small]
  change ((2^32 - 1 + b) % 2^32) % 2^64 = b-1
  omega

private theorem addrShift (m : Ram) (b : Nat) (hi : 2^32 ≤ (blockAddr m b 0).toNat) :
    blockAddr m b 0 >>> 32 ≠ 0 := by
  intro eq
  have ne := congrArg BitVec.toNat eq
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at ne
  change _ = 0 at ne
  omega
end Ramfs

namespace Ramfs
variable {io : KernelBuffer}
variable {r : KernelRun} {k l n d t pos b : Nat} {root sp base : Word} {m : Ram}

private theorem readSource (o : Ordinary r) (p : PagePrepared io r l root sp b pos d t)
    (f : Flow r k l (BufferMask io base 0 n)) (pages : ReadPool (r.state k).cpu.external)
    (nz : b ≠ 0) (ok : b ≤ capacity (r.state k).cpu.external) (small : b < 2^32) :
    Reached r (l+11) root 0x2033fe ∧ Still r l (l+11) ∧
    (∀ j, j ≠ 1 → j ≠ 2 → j ≠ 6 → reg (stage r (l+11)) j = reg (stage r l) j) ∧
    reg (stage r (l+11)) 6 = Direct.virtualAt (pageSrc (r.state k).cpu.external b pos 0) ∧
    reg (stage r (l+11)) 2 = num t := by
  have h := p.pc
  rw [ite_eq_right nz] at h
  obtain ⟨a,_⟩ := dec32Step o h 0xc9 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have c := blockShift o a.dest
  have pre := f.trans (.plain (a.still.trans c.still))
  have e := poolBase o c.dest (bootLoad pre pages)
  let pa := blockAddr (r.state k).cpu.external b 0
  have addr : reg (stage r (l+3)) 1 = pa := by
    have ax : reg (stage r (l+1)) 1 = ((lo (stage r l) 1 - 1).setWidth 64) := a.val
    rw [e.val,c.val,ax,lo,p.cx,decBlock b nz small,numShl _ _ (by omega),
      pool,readLoad pre _ _ (by decide),BitVec.add_comm]
    unfold pa blockAddr pool
    rw [show 2^12 = (4096:Nat) by decide,Nat.add_zero]
  have g : Changed r (l+3) root 0x2033e0 2 (reg (stage r (l+3)) 1) :=
    mov64RRStep o e.dest 0x48 0xca (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have u : Changed r (l+4) root 0x2033e4 2 (reg (stage r (l+4)) 2 >>> 32) :=
    (Trap.shr64Imm8Step o g.dest 0x48 0xea 32 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)).1
  have v := directBase o u.dest
  have w : Changed r (l+6) root 0x2033f1 6
      (reg (stage r (l+6)) 6 + reg (stage r (l+6)) 1) :=
    add64 o v.dest 0x48 0xce (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨x,z,_⟩ := test64SelfStep o w.dest 0x48 0xd2 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have flag : cc (stage r (l+8)) 4 = false := by
    change cc _ 4 = decide (reg (stage r (l+7)) 2 = 0) at z
    rw [z,w.other 2 (by decide),v.other 2 (by decide),u.val,g.val,addr]
    exact decide_eq_false (addrShift _ _ (pages.pages b nz ok 0 (by decide)).1)
  have y : Changed r (l+8) root 0x2033f8 6
      (if cc (stage r (l+8)) 4 then reg (stage r (l+8)) 1 else reg (stage r (l+8)) 6) :=
    cmov64 o x.dest 4 0x48 0xf1 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have a1 : Changed r (l+9) root 0x2033fb 6 (reg (stage r (l+9)) 6 + reg (stage r (l+9)) 0) :=
    add64 o y.dest 0x48 0xc6 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have a2 : Changed r (l+10) root 0x2033fe 2 (reg (stage r (l+10)) 12) :=
    mov64RRStep o a1.dest 0x4c 0xe2 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have keep (j : BitVec 5) (j1 : j ≠ 1) (j2 : j ≠ 2) (j6 : j ≠ 6) :
      reg (stage r (l+9)) j = reg (stage r l) j := by
    rw [y.other j j6,x.regs,w.other j j6,v.other j j6,u.other j j2,g.other j j2,
      e.other j j1,c.other j j1,a.other j j1]
  refine ⟨a2.dest,(((((((((a.still.trans c.still).trans e.still).trans g.still).trans u.still).trans
    v.still).trans w.still).trans x.still).trans y.still).trans a1.still).trans a2.still,?_,?_,?_⟩
  · intro j j1 j2 j6
    rw [a2.other j j2,a1.other j j6,keep j j1 j2 j6]
  · have hi := (pages.pages b nz ok (pos%4096) (by omega)).1
    rw [a2.other 6 (by decide),a1.val,keep 0 (by decide) (by decide) (by decide),p.ax,y.val,flag,
      ite_eq_right (by decide),x.regs,w.val,v.val,v.other 1 (by decide),u.other 1 (by decide),
      g.other 1 (by decide),addr,Direct.virtualAt,pageSrc,Nat.add_zero,
      ite_eq_right (by intro lt; omega),BitVec.add_assoc]
    unfold pa
    rw [blockPlus,Nat.zero_add,BitVec.add_comm]
  · rw [a2.val,a1.other 12 (by decide),keep 12 (by decide) (by decide) (by decide),p.cx12]
end Ramfs

namespace Ramfs
variable {io : KernelBuffer}
variable {r : KernelRun} {k l n d t pos b : Nat} {root sp base : Word} {m : Ram}

theorem read_allocated (o : Ordinary r) (p : PagePrepared io r l root sp b pos d t)
    (f : Flow r k l (BufferMask io base 0 n)) (pages : ReadPool (r.state k).cpu.external)
    (nz : b ≠ 0) (ok : b ≤ capacity (r.state k).cpu.external) (small : b < 2^32)
    (area : Clearable (r.state k).cpu.external io.base n) (positive : 0 < t)
    (le : d+t ≤ n) (cap : n ≤ 8388608) (fit : pos%4096+t ≤ 4096)
    (bd : base.toNat ≤ 0x1600000) (map : Direct.Mapped r k root) :
    ∃ u, PageResult io r l u root sp d t
      (fun j => physical (r.state k).cpu.external b (pos%4096+j)) := by
  have := io.low
  have := io.high
  obtain ⟨pc,st,keep,si,dx⟩ := readSource o p f pages nz ok small
  have pre := f.trans (.plain st)
  have batch := pageBatch (io:=io) pages nz ok area le cap fit
  have di : reg (stage r (l+11)) 7 = Direct.virtualAt (pageDst io d 0) := by
    rw [keep 7 (by decide) (by decide) (by decide),p.di,Direct.virtualAt,pageDst,Nat.add_zero,
      ite_eq_left (by rw [byteLoc (io:=io) (by omega)]; omega)]
  obtain ⟨back,ptr,kept,moved⟩ := copyPage (wr:=false) o pc (readMap pre bd cap map)
    (flowSpace (.plain (P:=fun _ => False) st) p.room)
    ((keep 4 (by decide) (by decide) (by decide)).trans p.ptr) (batch.grow pre)
    di si dx positive (by omega)
  refine ⟨_,back,(Flow.plain st).trans (moved.flow.allow ?_),?_,?_⟩
  · intro x hx
    rcases hx with stack|⟨j,hj,rfl⟩
    · exact .inl stack
    · right
      rw [pageDst,byteLoc (io:=io) (by omega)]
      omega
  · intro j hj
    by_cases j4 : j = 4
    · rw [j4,ptr,p.ptr]
    have free : j ∉ Direct.copyClobbers ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 6 := by
      simp [readSaved,readRegs] at hj
      rcases hj with h|h|h|h|h|h|h <;> rw [h] at j4 ⊢ <;> first | decide | exact False.elim (j4 rfl)
    exact (kept j free.1).trans (keep j free.2.1 free.2.2.1 free.2.2.2)
  · intro j hj
    have src := pages.pages b nz ok (pos%4096+j) (by omega)
    have hi : 2^32 ≤ (pageSrc (r.state k).cpu.external b pos j).toNat := src.1
    have eq := pre.frame _ (.inr (.inr hi)) (by unfold BufferMask StackPart; omega)
    refine (moved.copied j hj).trans (eq.trans ?_)
    unfold physical ramReadByte
    have present := src.2.2
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp present
    rw [pageSrc,hv]
    exact congrArg some (congrArg (fun x : Option UInt8 => x.getD 0) hv).symm

end Ramfs

namespace Ramfs
variable {io : KernelBuffer}
variable {r : KernelRun} {k l u n d t off : Nat} {root sp base : Word} {i : Slot}

structure ReadEnvironment (io : KernelBuffer) (r : KernelRun) (k : Nat) (root : Word) (i : Slot) (off n : Nat) : Prop where
  live : Resident (r.state k).cpu.external
  map : Direct.Mapped r k root
  pages : ReadPool (r.state k).cpu.external
  inv : RamfsInvariants (r.state k).cpu.external
  area : Clearable (r.state k).cpu.external io.base n
  cap : n ≤ 8388608
  endPos : off+n ≤ fileSize (r.state k).cpu.external i

def pageData (m : Ram) (i : Slot) (pos j : Nat) :=
  let b := blockNo m i (pos/4096)
  if b = 0 then 0 else physical m b (pos%4096+j)

structure ReadBoundary (io : KernelBuffer) (r : KernelRun) (l : Nat) (root sp : Word) (i : Slot) (off n d : Nat) : Prop where
  more : d < n → ReadCursor r l root sp io.base i off n d
  stop : d = n → Reached r l root 0x203451
  count : reg (stage r l) 3 = num n
  ptr : reg (stage r l) 4 = sp

private theorem readAdvance {data : Nat → UInt8} {b : Nat}
    (o : Ordinary r) (s : ReadCursor r l root sp io.base i off n d)
    (p : PagePrepared io r (l+15) root sp b (off+d) d t) (st : Still r l (l+15))
    (keep : ∀ j, j ∈ readRegs → reg (stage r (l+15)) j = reg (stage r l) j)
    (pg : PageResult io r (l+15) u root sp d t data) (le : d+t ≤ n) (cap : n ≤ 8388608) :
    ReadBoundary io r (u+3) root sp i off n (d+t) ∧
    Flow r l (u+3) (BufferMask io sp d (d+t)) ∧
    ∀ j < t, (r.state (u+3)).cpu.external[io.byte (d+j)]? = some (data j) := by
  have := io.low
  have := io.high
  have a : Changed r u root 0x203406 14 (reg (stage r u) 14 + reg (stage r u) 12) :=
    add64 o pg.pc 0x4d 0xe6 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have saved (j : BitVec 5) (hj : j ∈ readRegs) : reg (stage r u) j = reg (stage r l) j :=
    (pg.keep j (List.mem_cons_of_mem 12 hj)).trans (keep j hj)
  have next : reg (stage r (u+1)) 14 = num (d+t) := by
    rw [a.val,saved 14 (by decide),s.done,pg.keep 12 (by decide),p.cx12,num_add]
  obtain ⟨v,cf⟩ := cmp64RRStep o a.dest 0x49 0xde (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have flag : cc (stage r (u+2)) 3 = !(decide (d+t < n)) := by
    rw [cc,cf,condHolds_3]
    change (!decide ((reg (stage r (u+1)) 14).toNat < (reg (stage r (u+1)) 3).toNat)) = _
    rw [next,a.other 3 (by decide),saved 3 (by decide),s.count,wordValue (by omega),wordValue (by omega)]
  have br := cond8 o v.dest 3 0x46 _ flag (by constructor; decide; decide; kernel_rfl) (by decide)
  have still := (a.still.trans v.still).trans br.still
  have flow := ((Flow.plain st).trans pg.flow).trans (.plain still)
  have kept (j : BitVec 5) (hj : j ∈ readRegs) (ne : j ≠ 14) :
      reg (stage r (u+3)) j = reg (stage r l) j := by
    rw [br.regs,v.regs,a.other j ne,saved j hj]
  have count := (kept 3 (by decide) (by decide)).trans s.count
  have ptr := (kept 4 (by decide) (by decide)).trans s.ptr
  refine ⟨⟨?_,?_,count,ptr⟩,flow,?_⟩
  · intro gt
    rw [decide_eq_true gt] at br
    refine ⟨br.dest,ptr,?_,flowContains flow s.args ?_,flowSpace flow s.room,
      (kept 13 (by decide) (by decide)).trans s.stride,count,
      (kept 15 (by decide) (by decide)).trans s.offset,?_⟩
    · rw [kept 5 (by decide) (by decide),s.bp]
    · intro j hj hx
      have := s.args.lo
      have := s.args.hi
      have := Pipes.small_add (a:=sp) (i:=j) (by omega)
      unfold BufferMask StackPart at hx
      omega
    · rw [br.regs,v.regs,next]
  · intro eq
    rw [decide_eq_false (by omega : ¬ d+t<n)] at br
    exact br.dest
  · intro j hj
    rw [still.frame _ (by rw [byteLoc (io:=io) (by omega)]; omega),pg.bytes j hj]

theorem read_iteration (o : Ordinary r) (s : ReadCursor r l root sp io.base i off n d)
    (env : ReadEnvironment io r k root i off n) (lt : d < n)
    (f : Flow r k l (BufferMask io base 0 n)) (bd : base.toNat ≤ 0x1600000) :
    let t := chunk (off+d) (n-d)
    ∃ u, ReadBoundary io r u root sp i off n (d+t) ∧ Flow r l u (BufferMask io sp d (d+t)) ∧
      ∀ j < t, (r.state u).cpu.external[io.byte (d+j)]? =
        some (pageData (r.state k).cpu.external i (off+d) j) := by
  have bound := Nat.le_trans env.endPos (env.inv.size i)
  obtain ⟨p,st,keep⟩ := read_prepare o s lt bound f env.live
  have front := f.trans (.plain st)
  obtain ⟨pos,sub,fit⟩ := chunk_bounds (off+d) (n:=n-d) (by omega)
  let b := blockNo (r.state k).cpu.external i ((off+d)/4096)
  have doPage : ∃ u, PageResult io r (l+15) u root sp d (chunk (off+d) (n-d))
      (pageData (r.state k).cpu.external i (off+d)) := by
    by_cases nz : b = 0
    · have eq : pageData (r.state k).cpu.external i (off+d) = fun _ => 0 := by
        funext j; exact ite_eq_left nz
      rw [eq]
      unfold b at nz
      rw [nz] at p
      exact read_hole o p (env.area.flow front) pos (by omega) env.cap
    · have own : owns (r.state k).cpu.external i ((off+d)/4096) b := ⟨by omega,nz,rfl⟩
      have eq : pageData (r.state k).cpu.external i (off+d) =
          fun j => physical (r.state k).cpu.external b ((off+d)%4096+j) := by
        funext j; exact ite_eq_right nz
      rw [eq]
      exact read_allocated o p front env.pages nz (env.inv.valid own).2.2.2
        (BitVec.isLt _) env.area pos (by omega) env.cap fit bd env.map
  obtain ⟨u,pg⟩ := doPage
  exact ⟨_,readAdvance o s p st keep pg (by omega) env.cap⟩

end Ramfs

namespace Ramfs
variable {io : KernelBuffer}
variable {r : KernelRun} {k l u n d t off : Nat} {root sp base : Word} {i : Slot}

private theorem readBody (o : Ordinary r) (env : ReadEnvironment io r k root i off n)
    (bd : base.toNat ≤ 0x1600000) (le : sp.toNat ≤ base.toNat)
    (budget : Nat) (fuel : n ≤ d+budget)
    (s : ReadCursor r l root sp io.base i off n d) (lt : d < n)
    (f : Flow r k l (BufferMask io base 0 n)) :
    ∃ u, ReadBoundary io r u root sp i off n n ∧ Flow r l u (BufferMask io sp d n) ∧
      ReadPages (r.state k).cpu.external (r.state u).cpu.external i io.byte off d (n-d) := by
  have := io.low
  have := io.high
  induction budget generalizing l d with
  | zero => omega
  | succ budget ih =>
    obtain ⟨v,next,step,bytes⟩ := read_iteration o s env lt f bd
    let t := chunk (off+d) (n-d)
    have bounds : 0 < t ∧ t ≤ n-d := by
      have h := chunk_bounds (off+d) (n:=n-d) (by omega)
      exact ⟨h.1,h.2.1⟩
    have rest : ∃ u, ReadBoundary io r u root sp i off n n ∧ Flow r v u (BufferMask io sp (d+t) n) ∧
        ReadPages (r.state k).cpu.external (r.state u).cpu.external i io.byte off (d+t) (n-(d+t)) := by
      by_cases more : d+t < n
      · exact ih (by omega) (next.more more) more (f.trans (step.allow (by
          intro x hx
          change BufferMask io sp d (d+t) x at hx
          unfold BufferMask StackPart at hx ⊢
          omega)))
      · have eq : d+t = n := by omega
        change ReadBoundary io r v root sp i off n (d+t) at next
        rw [eq] at next
        rw [eq,Nat.sub_self]
        exact ⟨v,next,.refl,.stop n⟩
    obtain ⟨u,stop,tail,read⟩ := rest
    refine ⟨u,stop,(step.allow ?_).trans (tail.allow ?_),.more d (n-d) (by omega) ?_ ?_⟩
    · intro x hx
      change BufferMask io sp d (d+t) x at hx
      unfold BufferMask StackPart at hx ⊢
      omega
    · intro x hx
      unfold BufferMask StackPart at hx ⊢
      omega
    · intro j hj
      change j < t at hj
      have := env.cap
      have loc := byteLoc (io:=io) (d:=d+j) (by omega)
      exact (tail.frame _ (.inl (by omega)) (by unfold BufferMask StackPart; omega)).trans (bytes j hj)
    · rw [Nat.sub_sub]
      exact read

private theorem pages_still (pages : ReadPages (r.state k).cpu.external (r.state l).cpu.external
    i io.byte off d n) (bound : d+n ≤ 8388608) (st : Still r l u) :
    ReadPages (r.state k).cpu.external (r.state u).cpu.external i io.byte off d n := by
  have := io.low
  have := io.high
  induction pages with
  | stop d => exact .stop d
  | more d n h bytes rest ih =>
    have := (chunk_bounds (off+d) h).2.1
    refine .more d n h ?_ (ih (by omega))
    intro j hj
    exact (st.frame _ (by rw [byteLoc (io:=io) (by omega)]; omega)).trans (bytes j hj)
end Ramfs

namespace Ramfs
variable {io : KernelBuffer}
variable {r : KernelRun} {k l n : Nat} {root ret off len : Word} {i : Slot}

private theorem rdStart (o : Ordinary r) (s : ReadLoopStart r k root ret off len i)
    (space : Space (r.state k).cpu.external (reg (stage r k) 4) 9)
    (dx : reg (stage r k) 2 = io.base) :
    let n := readLen (r.state k).cpu.external i off.toNat len.toNat
    ReadCursor r (k+22) root (reg (stage r (k+7)) 4-8) io.base i off.toNat n 0 ∧
    Flow r (k+7) (k+22) (StackPart (reg (stage r (k+7)) 4)) := by
  have a : Changed r (k+19) root 0x2033c1 15 (reg (stage r (k+19)) 6) :=
    mov64RRStep o s.dest 0x49 0xf7 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have b : Changed r (k+20) root 0x2033c4 14 0 :=
    xor32SelfRexStep o a.dest 0x45 0xf6 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have c := jump8 o b.dest 0x45 (by constructor; decide; decide; kernel_rfl) (by decide)
  have st := (a.still.trans b.still).trans c.still
  have f := s.flow.trans (.plain st)
  have keep (j : BitVec 5) (j14 : j ≠ 14) (j15 : j ≠ 15) :
      reg (stage r (k+22)) j = reg (stage r (k+19)) j := by
    rw [c.regs,b.other j j14,a.other j j15]
  have cell := s.saved.stack.free.fst
  refine ⟨⟨c.dest,(keep 4 (by decide) (by decide)).trans s.ptr,?_,⟨f.cell cell,?_⟩,?_,
    (keep 13 (by decide) (by decide)).trans s.stride,(keep 3 (by decide) (by decide)).trans s.count,
    ?_,(c.regs 14).trans b.val⟩,f⟩
  · rw [keep 5 (by decide) (by decide),s.bp,s.saved.pos]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  · rw [stillMemLoadEq st _ _ cell.hi,s.destWord,dx]
  · have room := (flowSpace f (flowSpace s.saved.flow space)).rest.rest.rest.rest.rest.rest.rest
    rw [s.saved.pos]
    have eq : reg (stage r k) 4-48-8 = reg (stage r k) 4-8-8-8-8-8-8-8 := by
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact congrArg (reg (stage r k) 4 + ·) (by decide)
    rw [eq]; exact room
  · rw [c.regs,b.other 15 (by decide),a.val,s.offset,num,BitVec.ofNat_toNat,BitVec.setWidth_eq]

private theorem rdReturn (o : Ordinary r) (s : Saved r k root ret .rd 1) (low : ret.toNat < 2^32)
    (cap : n ≤ 8388608)
    (stop : ReadBoundary io r l root (reg (stage r (k+7)) 4-8) i off.toNat n n)
    (flow : Flow r (k+7) l (BufferMask io (reg (stage r (k+7)) 4) 0 n)) :
    SyscallResult r k (l+9) root ret (reg (stage r k) 4) (num n)
      (BufferMask io (reg (stage r k) 4) 0 n) ∧ Still r l (l+9) := by
  have := io.low
  have := io.high
  have a : Changed r l root 0x203454 0 (reg (stage r l) 3) :=
    mov64RRStep o (stop.stop rfl) 0x48 0xd8 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have b : Changed r (l+1) root 0x203458 4 (reg (stage r (l+1)) 4 + 8) :=
    add64Imm8Step o a.dest 0x48 0xc4 8 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have ptr : reg (stage r (l+2)) 4 = reg (stage r (k+7)) 4 := by
    rw [b.val,a.other 4 (by decide),stop.ptr,BitVec.sub_add_cancel]
  have st := a.still.trans b.still
  have body := flow.trans (.plain st)
  have above : Pipes.Above (r.state (l+2)).cpu.external (r.state (k+7)).cpu.external
      (reg (stage r (k+7)) 4) := by
    intro x lo hi
    have := s.stack.words.first.lo
    exact body.frame x (.inl hi) (by unfold BufferMask StackPart; omega)
  have done := restoreFrame .rd o b.dest (ptr.trans s.pos)
    (s.stack.words.survive ⟨above,ptr⟩) low
  have tail := st.trans done.steps
  refine ⟨⟨done.dest,done.ptr,done.answer.trans ((b.other 0 (by decide)).trans
    (a.val.trans stop.count)),done.saved,?_⟩,tail⟩
  refine (s.flow.allow fun _ hx => .inl hx).trans ((flow.allow ?_).trans (.plain tail))
  intro x hx
  have := s.bound
  unfold BufferMask StackPart at hx ⊢
  omega
end Ramfs

namespace Ramfs
variable {io : KernelBuffer}
variable {r : KernelRun} {k l n : Nat} {root ret off len : Word} {i : Slot}

theorem ramfs_read_kernel (o : Ordinary r) (h : Entering r k root 0x203380 ret 7)
    (space : Space (r.state k).cpu.external (reg (stage r k) 4) 9)
    (live : Resident (r.state k).cpu.external) (map : Direct.Mapped r k root)
    (poolOk : ReadPool (r.state k).cpu.external) (inv : RamfsInvariants (r.state k).cpu.external)
    (arg : lo (stage r k) 7 = BitVec.ofNat 32 i.val) (si : reg (stage r k) 6 = off)
    (dx : reg (stage r k) 2 = io.base) (cx : reg (stage r k) 1 = len)
    (area : Clearable (r.state k).cpu.external io.base
      (readLen (r.state k).cpu.external i off.toNat len.toNat)) :
    let n := readLen (r.state k).cpu.external i off.toNat len.toNat
    ∃ t, SyscallResult r k t root ret (reg (stage r k) 4) (num n)
        (BufferMask io (reg (stage r k) 4) 0 n) ∧
      ReadPages (r.state k).cpu.external (r.state t).cpu.external i io.byte off.toNat 0 n := by
  let n := readLen (r.state k).cpu.external i off.toNat len.toNat
  have start := ramfs_read_kernel_start o h live arg si cx
  dsimp only
  split at start
  · rename_i zero
    obtain ⟨t,z⟩ := start
    rw [zero]
    exact ⟨t,⟨z.dest,z.rsp,z.rax,z.callee,z.flow.allow (fun _ hx => .inl hx)⟩,.stop 0⟩
  rename_i nz
  have positive : 0 < n := Nat.pos_of_ne_zero nz
  have bound : off.toNat + n ≤ fileSize (r.state k).cpu.external i := by
    unfold n readLen at positive ⊢
    omega
  have cap : n ≤ 8388608 := by have := inv.size i; omega
  have env : ReadEnvironment io r k root i off.toNat n := ⟨live,map,poolOk,inv,area,cap,bound⟩
  obtain ⟨s,f⟩ := rdStart (io:=io) o start space dx
  have bd := h.stack.words.first.hi
  have top := start.saved.bound
  have addr := sub8Bound start.saved.stack.free.fst
  have pre : Flow r k (k+22) (BufferMask io (reg (stage r k) 4) 0 n) :=
    (start.saved.flow.allow (fun _ hx => .inl hx)).trans
      (f.allow (fun _ hx => .inl ⟨hx.1,Nat.lt_of_lt_of_le hx.2 top⟩))
  obtain ⟨u,stop,body,pages⟩ := readBody o env (base:=reg (stage r k) 4)
    (by omega) (by omega) n (by omega) s positive pre
  have full : Flow r (k+7) u (BufferMask io (reg (stage r (k+7)) 4) 0 n) :=
    (f.allow (fun _ hx => .inl hx)).trans (body.allow (by
      intro x hx
      unfold BufferMask StackPart at hx ⊢
      omega))
  obtain ⟨result,tail⟩ := rdReturn (off:=off) o start.saved h.low cap stop full
  rw [Nat.sub_zero] at pages
  exact ⟨_,result,pages_still (io:=io) pages (by rw [Nat.zero_add]; exact cap) tail⟩

theorem ramfs_read_kernel_scratch (o : Ordinary r) (h : Entering r k root 0x203380 ret 7)
    (space : Space (r.state k).cpu.external (reg (stage r k) 4) 9)
    (live : Resident (r.state k).cpu.external) (map : Direct.Mapped r k root)
    (poolOk : ReadPool (r.state k).cpu.external) (inv : RamfsInvariants (r.state k).cpu.external)
    (arg : lo (stage r k) 7 = BitVec.ofNat 32 i.val) (si : reg (stage r k) 6 = off)
    (dx : reg (stage r k) 2 = 0x629980) (cx : reg (stage r k) 1 = len)
    (area : Clearable (r.state k).cpu.external 0x629980
      (readLen (r.state k).cpu.external i off.toNat len.toNat))
    (_cap : readLen (r.state k).cpu.external i off.toNat len.toNat ≤ 4096) :
    let n := readLen (r.state k).cpu.external i off.toNat len.toNat
    ∃ t, SyscallResult r k t root ret (reg (stage r k) 4) (num n)
        (ReadMask (reg (stage r k) 4) 0 n) ∧
      ReadPages (r.state k).cpu.external (r.state t).cpu.external i Pipes.scratch off.toNat 0 n :=
  ramfs_read_kernel (io:=syscallBuffer) o h space live map poolOk inv arg si dx cx area

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t off done : Nat} {root ret sp : Word} {i : Slot}

def WriteKernelMask (sp : Word) (x : Word) :=
  StackPart sp x ∨ RamfsBytes x ∨ 2^32 ≤ x.toNat

private theorem defaultError (o : Ordinary r) (h : Reached r k root 0x203774) :
    Changed r k root 0x20377b 0 noSpace ∧ flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x20377b
    (mov_r64_imm32_effect_step 0x203774 0x48 0xc0 (by decide) rfl rfl 0xffffffe4)
    (mov_r64_imm32_effect_exact 0x203774 0x48 0xc0 (by decide) rfl rfl 0xffffffe4)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  refine ⟨?_,?_⟩
  · exact Fetched.change step o e.writes fun j ne =>
      e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by change _ ∉ [Component.reg 0,.rip]; simp) rfl

private theorem compareSize (o : Ordinary r) (h : Reached r k root 0x203784)
    (ptr : reg (stage r k) 0 = inodeAt i+8) (live : Resident (r.state k).cpu.external) :
    Retained r k root 0x203787 ∧
    cc (stage r (k+1)) 6 = decide ((reg (stage r k) 3).toNat ≤ fileSize (r.state k).cpu.external i) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have ib := i.isLt
  have loc := inodeAt_val i
  have loc8 := Pipes.small_add (a:=inodeAt i) (i:=8) (by omega)
  change (inodeAt i+8).toNat = _ at loc8
  have rd : Backed (r.state k).cpu.external (reg (stage r k) 0 + 0) 8 := by
    rw [ptr,show inodeAt i+8+(0:Word) = inodeAt i+8 from BitVec.add_zero _]
    exact live.backed (by omega) (by omega)
  have b := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x203787
    (cmp_r64_m64_effect_step_data 0x203784 0x48 (by decide) 3 (.base 0 .none) (by decide) rfl rfl)
    (cmp_r64_m64_effect_exact_data 0x203784 0x48 (by decide) 3 (.base 0 .none) (by decide) rfl rfl)
    ⟨h.pc,b.limit,b⟩ (by constructor; decide; decide; kernel_rfl) rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  have z : flags t = cmpSpec (reg (stage r k) 3)
      (memLoad (stage r k).external (reg (stage r k) 0 + 0) 64) := exactFlags e.flags
  rw [cc,(Fetched.result step o).next o]
  change condHolds 6 (flags t) = _
  rw [z,Backed.load (n:=64) b,stage_ram,ptr,show inodeAt i+8+(0:Word) = inodeAt i+8 from BitVec.add_zero _,
    cmpLE]
  rfl

def sizeMask (i : Slot) := RangeMask (inodeAt i+8) 8

private theorem sizeMask_small (i : Slot) (x : Word) (h : sizeMask i x) : RamfsBytes x := by
  have ib := i.isLt
  have loc := inodeAt_val i
  have loc8 := Pipes.small_add (a:=inodeAt i) (i:=8) (by omega)
  change (inodeAt i+8).toNat = _ at loc8
  unfold sizeMask RangeMask at h
  unfold RamfsBytes
  omega

theorem ramfs_write_commit (o : Ordinary r) (h : Reached r k root 0x203784)
    (ptr : reg (stage r k) 0 = inodeAt i+8) (live : Resident (r.state k).cpu.external) :
    ∃ l, Reached r l root 0x20378c ∧ Flow r k l (sizeMask i) ∧
      (∀ j, reg (stage r l) j = reg (stage r k) j) ∧
      fileSize (r.state l).cpu.external i =
        max (fileSize (r.state k).cpu.external i) (reg (stage r k) 3).toNat := by
  have ib := i.isLt
  have loc := inodeAt_val i
  have loc8 := Pipes.small_add (a:=inodeAt i) (i:=8) (by omega)
  change (inodeAt i+8).toNat = _ at loc8
  obtain ⟨a,fl⟩ := compareSize o h ptr live
  have b := cond8 o a.dest 6 3 _ fl (by constructor; decide; decide; kernel_rfl) (by decide)
  have st := a.still.trans b.still
  have regs (j : BitVec 5) : reg (stage r (k+2)) j = reg (stage r k) j := by rw [b.regs,a.regs]
  by_cases short : (reg (stage r k) 3).toNat ≤ fileSize (r.state k).cpu.external i
  · have here := b.dest
    rw [decide_eq_true short] at here
    refine ⟨k+2,here,.plain st,regs,?_⟩
    rw [Nat.max_eq_left short,fileSize,sizeWord,stillMemLoadEq st _ _ (by omega)]
    rfl
  have here := b.dest
  rw [decide_eq_false short] at here
  obtain ⟨c,after,_,_,rc,flow⟩ := Trap.store64Step o here 0x48 (by decide) (.base 0 .none)
    (by decide) rfl rfl 3 (by constructor; decide; decide; kernel_rfl) (dst:=inodeAt i+8)
    (by change reg (stage r (k+2)) 0 + 0 = _; rw [regs,ptr]; exact BitVec.add_zero _)
    ((live.flow (P:=sizeMask i) (.plain st)).writable (by omega) (by omega)) (by omega)
  refine ⟨k+3,c,(Flow.plain st).trans flow,fun j => (rc j).trans (regs j),?_⟩
  rw [Nat.max_eq_right (Nat.le_of_not_le short),fileSize,sizeWord,
    memLoad_after_store_self after (by omega) (by decide) (by decide)]
  exact congrArg BitVec.toNat (regs 3)

structure WriteStop (r : KernelRun) (k l : Nat) (root ret : Word) (i : Slot)
    (off done : Nat) : Prop where
  saved : Saved r k root ret .wr 9
  pc : Reached r l root 0x203771
  flow : Flow r (k+7) l (WriteKernelMask (reg (stage r (k+7)) 4))
  ptr : reg (stage r l) 4 = reg (stage r (k+7)) 4-72
  size : Contains (r.state l).cpu.external (reg (stage r l) 5 + (0xb0#8).signExtend 64) (inodeAt i+8)
  bx : reg (stage r l) 3 = num off
  count : reg (stage r l) 12 = num done

private theorem finishWrite (o : Ordinary r) (s : Saved r k root ret .wr 9)
    (low : ret.toNat < 2^32) (h : Reached r l root 0x20378f)
    (pos : reg (stage r l) 4 = reg (stage r (k+7)) 4 - 72)
    (flow : Flow r (k+7) l (WriteKernelMask (reg (stage r (k+7)) 4))) :
    SyscallResult r k (l+8) root ret (reg (stage r k) 4) (reg (stage r l) 0)
      (WriteKernelMask (reg (stage r k) 4)) ∧ Still r l (l+8) := by
  have a : Changed r l root 0x203793 4 (reg (stage r l) 4 + 72) :=
    add64Imm8Step o h 0x48 0xc4 72 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have ptr : reg (stage r (l+1)) 4 = reg (stage r (k+7)) 4 := by
    rw [a.val,pos,BitVec.sub_add_cancel]
  have body := flow.trans (.plain a.still)
  have above : Pipes.Above (r.state (l+1)).cpu.external (r.state (k+7)).cpu.external
      (reg (stage r (k+7)) 4) := by
    intro x lo hi
    have := s.stack.words.first.lo
    exact body.frame x (.inl hi) (by unfold WriteKernelMask StackPart RamfsBytes; omega)
  have done := restoreFrame .wr o a.dest (ptr.trans s.pos)
    (s.stack.words.survive ⟨above,ptr⟩) low
  have tail := a.still.trans done.steps
  refine ⟨⟨done.dest,done.ptr,done.answer.trans (a.other 0 (by decide)),done.saved,?_⟩,tail⟩
  refine (s.flow.allow fun _ hx => .inl hx).trans ((flow.allow ?_).trans (.plain tail))
  intro x hx
  have := s.bound
  unfold WriteKernelMask StackPart RamfsBytes at hx ⊢
  omega

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t off done : Nat} {root ret : Word} {i : Slot}

theorem ramfs_write_return (o : Ordinary r) (s : WriteStop r k l root ret i off done)
    (low : ret.toNat < 2^32) (live : Resident (r.state l).cpu.external)
    (bound : off+done ≤ 8388608) :
    ∃ t, SyscallResult r k t root ret (reg (stage r k) 4) (if done = 0 then noSpace else num done)
      (WriteKernelMask (reg (stage r k) 4)) ∧ Flow r l t (fun x => done ≠ 0 ∧ sizeMask i x) ∧
      fileSize (r.state t).cpu.external i =
        (if done = 0 then fileSize (r.state l).cpu.external i
          else max (fileSize (r.state l).cpu.external i) (off+done)) := by
  have ib := i.isLt
  have loc := inodeAt_val i
  have loc8 := Pipes.small_add (a:=inodeAt i) (i:=8) (by omega)
  change (inodeAt i+8).toNat = _ at loc8
  obtain ⟨a,z,_⟩ := test64SelfStep o s.pc 0x4d 0xe4 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨b,f⟩ := defaultError o a.dest
  have flag : cc (stage r (l+2)) 4 = decide (done = 0) := by
    change cc (stage r (l+1)) 4 = decide (reg (stage r l) 12 = 0) at z
    rw [cc,f,← cc,z,s.count,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    constructor
    · intro e
      have q := congrArg BitVec.toNat e
      rw [wordValue (by omega)] at q
      exact q
    · intro e; rw [e]; rfl
  have c := cond8 o b.dest 4 0x12 _ flag (by constructor; decide; decide; kernel_rfl) (by decide)
  have first := (a.still.trans b.still).trans c.still
  have keep (j : BitVec 5) (nj : j ≠ 0) : reg (stage r (l+3)) j = reg (stage r l) j := by
    rw [c.regs,b.other j nj,a.regs]
  have here := c.dest
  by_cases zero : done = 0
  · rw [decide_eq_true zero] at here
    obtain ⟨ans,ep⟩ := finishWrite o s.saved low here ((keep 4 (by decide)).trans s.ptr)
      (s.flow.trans (.plain first))
    have ax : reg (stage r (l+3)) 0 = noSpace := by rw [c.regs,b.val]
    rw [ax] at ans
    rw [ite_eq_left zero,ite_eq_left zero]
    refine ⟨_,ans,.plain (first.trans ep),?_⟩
    rw [fileSize,sizeWord,stillMemLoadEq (first.trans ep) _ _ (by omega)]; rfl
  rw [decide_eq_false zero] at here
  have d : Changed r (l+3) root 0x203780 3 (reg (stage r (l+3)) 3 + reg (stage r (l+3)) 12) :=
    add64 o here 0x4c 0xe3 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have pre := first.trans d.still
  have addr := s.size.move pre.frame
  have e : Changed r (l+4) root 0x203784 0
      (memLoad (r.state (l+4)).cpu.external (reg (stage r l) 5 + (0xb0#8).signExtend 64) 64) :=
    Trap.load64Step o d.dest 0x48 (by decide) (.base 5 (.d8 0xb0)) (by decide) rfl rfl 0 (by constructor; decide; decide; kernel_rfl)
      (by change reg (stage r (l+4)) 5 + (0xb0#8).signExtend 64 = _
          rw [d.other 5 (by decide),keep 5 (by decide)]) addr.writable.toBacked
  have pos : reg (stage r (l+5)) 3 = num (off+done) := by
    rw [e.other 3 (by decide),d.val,keep 3 (by decide),keep 12 (by decide),s.bx,s.count,num_add]
  have before := pre.trans e.still
  obtain ⟨u,pc,fl,regs,sz⟩ := ramfs_write_commit o e.dest (e.val.trans addr.value)
    (live.flow (P:=sizeMask i) (.plain before))
  have g : Changed r u root 0x20378f 0 (reg (stage r u) 12) :=
    mov64RRStep o pc 0x4c 0xe0 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have ax : reg (stage r (u+1)) 0 = num done := by
    rw [g.val,regs,e.other 12 (by decide),d.other 12 (by decide),keep 12 (by decide),s.count]
  have ptr : reg (stage r (u+1)) 4 = reg (stage r (k+7)) 4-72 := by
    rw [g.other 4 (by decide),regs,e.other 4 (by decide),d.other 4 (by decide),keep 4 (by decide),s.ptr]
  have body := ((Flow.plain before).trans fl).trans (.plain g.still)
  obtain ⟨ans,ep⟩ := finishWrite o s.saved low g.dest ptr
    (s.flow.trans (body.allow fun x hx => .inr (.inl (sizeMask_small i x hx))))
  rw [ax] at ans
  rw [ite_eq_right zero,ite_eq_right zero]
  refine ⟨_,ans,(body.trans (.plain ep)).allow (fun _ hx => ⟨zero,hx⟩),?_⟩
  have old : fileSize (r.state (l+5)).cpu.external i = fileSize (r.state l).cpu.external i := by
    rw [fileSize,sizeWord,stillMemLoadEq before _ _ (by omega)]; rfl
  rw [old,pos,wordValue (by omega)] at sz
  rw [fileSize,sizeWord,stillMemLoadEq (g.still.trans ep) _ _ (by omega)]
  exact sz

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l u n j d : Nat} {sp w root ret off len : Word} {i : Slot} {m : Ram}

def localAt (sp : Word) (d : Nat) := sp - num (8*d)
def localMask (sp : Word) (d : Nat) := RangeMask (localAt sp d) 8

private theorem nthCell (room : Space m sp n) (lt : j < n) :
    Cell m (localAt sp (j+1)) := by
  induction j generalizing n sp with
  | zero =>
    cases n with
    | zero => omega
    | succ n => exact room.fst
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      have eq : localAt sp (j+1+1) = localAt (sp-8) (j+1) := by
        rw [localAt,localAt,BitVec.sub_sub,show (8 : Word) = num 8 from rfl,num_add,
          show 8*(j+1+1) = 8+8*(j+1) by omega]
      rw [eq]
      exact ih room.rest (by omega)

private theorem localCell (room : Space m sp 9) (pos : 0 < d) (bd : d ≤ 9) :
    Cell m (localAt sp d) := by
  cases d with
  | zero => omega
  | succ d => exact nthCell room bd

private theorem localLoc (room : Space m sp 9) (pos : 0 < d) (bd : d ≤ 9) :
    (localAt sp d).toNat + 8*d = sp.toNat := by
  have base := room.fst.hi
  have below := Direct.stackBelow room.fst
  have lo := room.fst.lo
  rw [localAt,sub_word_toNat (by rw [wordValue (by omega)]; omega),wordValue (by omega)]
  omega

private theorem localFrame (room : Space m sp 9) (pos : 0 < d) (bd : d ≤ 9) :
    ∀ x, localMask sp d x → StackPart sp x := by
  have lo := (localCell room pos bd).lo
  have eq := localLoc room pos bd
  rintro x ⟨h,g⟩
  exact ⟨by omega,by omega⟩

private theorem keepLocal (room : Space (r.state k).cpu.external sp 9)
    (f : Flow r k l (localMask sp d)) (c : Contains (r.state k).cpu.external (localAt sp j) w)
    (ok : 0 < d ∧ d ≤ 9 ∧ 0 < j ∧ j ≤ 9 ∧ d ≠ j) :
    Contains (r.state l).cpu.external (localAt sp j) w := by
  have dj := localLoc room ok.1 ok.2.1
  have jj := localLoc room ok.2.2.1 ok.2.2.2.1
  have top := c.hi
  refine ⟨f.cell c.toCell,(flowMemLoadEq f _ _ top ?_).trans c.value⟩
  intro q hq hx
  have := Pipes.small_add (a:=localAt sp j) (i:=q) (by omega)
  unfold localMask RangeMask at hx
  omega

private theorem stash {p : Word} (o : Ordinary r) (h : Reached r k root p)
    (room : Space (r.state k).cpu.external sp 9) (d : Nat) (pos : 0 < d) (small : d ≤ 9)
    (rex : UInt8) (hr : RexWPrefix rex.toBitVec) (hb : rexB rex.toBitVec = 0)
    (hx : rexX rex.toBitVec = 0) (src : BitVec 3) (disp : BitVec 8)
    (part : Slice p (rex :: 0x89 :: (AddrMode.base 5 (.d8 disp)).modrm src ::
      (AddrMode.base 5 (.d8 disp)).tail))
    (addr : reg (stage r k) 5 + disp.signExtend 64 = localAt sp d) :
    Reached r (k+1) root (p+4) ∧ (∀ j, reg (stage r (k+1)) j = reg (stage r k) j) ∧
      Flow r k (k+1) (localMask sp d) ∧
      Contains (r.state (k+1)).cpu.external (localAt sp d)
        (reg (stage r k) (gprNumber 0 (rexR rex.toBitVec) src)) := by
  have c := localCell room pos small
  obtain ⟨pc,after,_,_,regs,fl⟩ := Trap.store64Step o h rex hr (.base 5 (.d8 disp))
    ((by decide +kernel : ∀ v : BitVec 8, (AddrMode.base 5 (.d8 v)).Valid) disp)
    hx hb src part (dst:=localAt sp d) addr c.writable c.hi
  exact ⟨pc,regs,fl,fl.cell c,(memLoad_after_store_self after c.hi (by decide) (by decide))⟩

structure WriteSetup (r : KernelRun) (k l : Nat) (root ret off len : Word) (i : Slot) (entry : Word := 0x20353f)
    (P : Word → Prop := StackPart (reg (stage r (k+7)) 4)) : Prop where
  start : WriteLoopStart r k root ret off len
  pc : Reached r l root entry
  flow : Flow r (k+7) l P
  ptr : reg (stage r l) 4 = reg (stage r (k+7)) 4-72
  bp : reg (stage r l) 5 = reg (stage r (k+7)) 4+40
  offset : reg (stage r l) 3 = off
  count : reg (stage r l) 14 = len
  stride : Contains (r.state l).cpu.external (localAt (reg (stage r (k+7)) 4) 1) (num (8296*i.val))
  src : Contains (r.state l).cpu.external (localAt (reg (stage r (k+7)) 4) 7) (reg (stage r k) 2)

theorem ramfs_write_size (o : Ordinary r) (s : WriteLoopStart r k root ret off len)
    (live : Resident (r.state k).cpu.external) (arg : lo (stage r k) 7 = BitVec.ofNat 32 i.val) :
    WriteSetup r k (k+26) root ret off len i
      (if fileSize (r.state k).cpu.external i < off.toNat then 0x2034d2 else 0x20353f) ∧
    reg (stage r (k+26)) 0 = sizeWord (r.state k).cpu.external i := by
  let sp := reg (stage r (k+7)) 4
  have a : Changed r (k+20) root 0x2034bb 0 ((lo (stage r (k+20)) 7).setWidth 64) :=
    mov32RRStep o s.dest 0xf8 rfl (by constructor; decide; decide; kernel_rfl)
  have b : Changed r (k+21) root 0x2034c2 0
      (BitVec.ofInt 64 ((reg (stage r (k+21)) 0).toInt * ((0x2068#32).signExtend 64).toInt)) :=
    imul64Imm32Step o a.dest 0x48 0xc0 (by decide) rfl 0x2068 (by constructor; decide; decide; kernel_rfl)
  have loc := inodeAt_val i
  have ib := i.isLt
  have idx : reg (stage r (k+22)) 0 = num (8296*i.val) := by
    unfold lo at arg
    rw [b.val,a.val,lo,s.di,arg,ofNat32_setWidth64 (by omega),inode_imul_stride]
  have before := a.still.trans b.still
  have prev (j : BitVec 5) (ne : j ≠ 0) : reg (stage r (k+22)) j = reg (stage r (k+20)) j :=
    (b.other j ne).trans (a.other j ne)
  have bp : reg (stage r (k+22)) 5 = sp+40 := by
    rw [prev 5 (by decide),s.bp,show sp = _ from s.saved.pos]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  have first := s.flow.trans (.plain before)
  have room := flowSpace first s.saved.stack.free
  have src : Contains (r.state (k+22)).cpu.external (localAt sp 7) (reg (stage r k) 2) :=
    ⟨localCell room (by decide) (by decide),(stillMemLoadEq before _ _
      (localCell room (d:=7) (by decide) (by decide)).hi).trans s.srcWord⟩
  obtain ⟨c,rc,fc,wc⟩ := stash o b.dest room 1 (by decide) (by decide) 0x48 (by decide) rfl rfl 0 0xd0 (by constructor; decide; decide; kernel_rfl)
    (by rw [bp,localAt,BitVec.add_assoc,BitVec.sub_eq_add_neg]; exact congrArg (sp + ·) (by decide))
  have stride : Contains (r.state (k+23)).cpu.external (localAt sp 1) (num (8296*i.val)) := by
    rw [←idx]; exact wc
  have flow := first.trans (fc.allow (localFrame room (by decide) (by decide)))
  have full := s.saved.flow.trans (flow.allow fun _ h => ⟨h.1,Nat.lt_of_lt_of_le h.2 s.saved.bound⟩)
  have sz : (inodeAt i+8).toNat = (inodeAt i).toNat+8 := Pipes.small_add (a:=inodeAt i) (i:=8) (by omega)
  have d : Changed r (k+23) root 0x2034cd 0 (sizeWord (r.state (k+23)).cpu.external i) :=
    Dispatch.load64Step o c 0x48 (by decide) 0 (.base 0 (.d32 0x222ae8)) (by decide)
      rfl rfl (by constructor; decide; decide; kernel_rfl) (a:=inodeAt i+8)
      (by change reg (stage r (k+23)) 0 + num 0x222ae8 = inodeAt i + num 8
          rw [rc,idx,inodeAt,num_add,num_add]; exact congrArg num (by omega))
      ((live.flow full).backed (by omega) (by omega))
  have ax : reg (stage r (k+24)) 0 = sizeWord (r.state k).cpu.external i :=
    d.val.trans (stackLoad full _ _ (by omega))
  obtain ⟨e,fl⟩ := cmp64RRStep o d.dest 0x48 0xd8 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have flag : cc (stage r (k+25)) 3 = !decide (fileSize (r.state k).cpu.external i < off.toNat) := by
    rw [cc,fl,condHolds_3]
    change (!decide ((reg (stage r (k+24)) 0).toNat < (reg (stage r (k+24)) 3).toNat)) = _
    rw [ax,d.other 3 (by decide),rc,prev 3 (by decide),s.offset]
    rfl
  have f := cond8 o e.dest 3 0x6d _ flag (by constructor; decide; decide; kernel_rfl) (by decide)
  have tail := (d.still.trans e.still).trans f.still
  have later (j : BitVec 5) (ne : j ≠ 0) : reg (stage r (k+26)) j = reg (stage r (k+22)) j := by
    rw [f.regs,e.regs,d.other j ne,rc]
  have pc : Reached r (k+26) root
      (if fileSize (r.state k).cpu.external i < off.toNat then 0x2034d2 else 0x20353f) := by
    by_cases gap : fileSize (r.state k).cpu.external i < off.toNat
    · rw [ite_eq_left (by omega)]
      rw [decide_eq_true gap] at f; exact f.dest
    · rw [ite_eq_right gap]
      rw [decide_eq_false gap] at f; exact f.dest
  refine ⟨⟨s,pc,flow.trans (.plain tail),?_,(later 5 (by decide)).trans bp,?_,?_,
    stride.move tail.frame,(keepLocal room fc src (by decide)).move tail.frame⟩,by rw [f.regs,e.regs,ax]⟩
  · rw [later 4 (by decide),prev 4 (by decide),s.ptr]
  · rw [later 3 (by decide),prev 3 (by decide),s.offset]
  · rw [later 14 (by decide),prev 14 (by decide),s.count]

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l u n j d : Nat} {sp w p root ret off len : Word} {i : Slot} {m : Ram}

private theorem highConstant (o : Ordinary r) (h : Reached r k root p) (op : UInt8)
    (hop : MovImmOpcode op) (imm : BitVec 32)
    (part : Slice p (0x41 :: op :: immBytes 32 imm)) :
    Changed r k root (p+6) (gprNumber 0 1 (opcodeReg op)) (imm.setWidth 64) ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+6)
    (mov_r32_imm32_rex_effect_step p 0x41 op (by decide) hop imm)
    (mov_r32_imm32_rex_effect_exact p 0x41 op (by decide) hop imm) h.pc part rfl rfl
  refine ⟨?_,?_⟩
  · exact Fetched.change step o e.writes fun j ne =>
      e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by change _ ∉ [Component.reg _,.rip]; simp) rfl

private theorem wrCmpLimit (o : Ordinary r) (h : Reached r k root 0x203559) :
    Retained r k root 0x20355f ∧ flags (stage r (k+1)) = cmpSpec (reg (stage r k) 0) 262144 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20355f
    (cmp_rax_imm32_effect_step 0x203559 0x48 262144 (by decide))
    (cmp_rax_imm32_effect_exact 0x203559 0x48 262144 (by decide)) h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]; exact exactFlags e.flags

private theorem wrLimit (o : Ordinary r) (h : Reached r k root 0x20354e)
    (live : LiveTables (r.state k).cpu.external) :
    Reached r (k+6) root 0x20356c ∧ Still r k (k+6) ∧
      reg (stage r (k+6)) 15 = num (wordCount (r.state k).cpu.external) ∧
      reg (stage r (k+6)) 12 = 0 ∧
      (∀ j, j ≠ 0 → j ≠ 12 → j ≠ 15 → reg (stage r (k+6)) j = reg (stage r k) j) := by
  have a : Changed r k root 0x203555 0 (memLoad (r.state k).cpu.external 0x20d008 64) :=
    Dispatch.load64Step o h 0x48 (by decide) 0 (.rip 0x9ab3) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
      rfl (live.backed (by decide) (by decide))
  have b : Changed r (k+1) root 0x203559 0 (reg (stage r (k+1)) 0 >>> 18) :=
    (Trap.shr64Imm8Step o a.dest 0x48 0xe8 18 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)).1
  obtain ⟨c,fl⟩ := wrCmpLimit o b.dest
  obtain ⟨d,fd⟩ := highConstant o c.dest 0xbf (by unfold MovImmOpcode; decide) 262144 (by constructor; decide; decide; kernel_rfl)
  have e : Changed r (k+4) root 0x203569 15
      (if cc (stage r (k+4)) 2 then reg (stage r (k+4)) 0 else reg (stage r (k+4)) 15) :=
    cmov64 o d.dest 2 0x4c 0xf8 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have f : Changed r (k+5) root 0x20356c 12 0 := xor32SelfRexStep o e.dest 0x45 0xe4
    (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  refine ⟨f.dest,((((a.still.trans b.still).trans c.still).trans d.still).trans e.still).trans f.still,
    ?_,f.val,?_⟩
  · have test : cc (stage r (k+4)) 2 = decide ((reg (stage r (k+2)) 0).toNat < 262144) := by
      rw [cc,fd,fl,condHolds_2]; rfl
    have v : reg (stage r (k+4)) 15 = 262144 := d.val
    rw [f.other 15 (by decide),e.val,test,d.other 0 (by decide),c.regs,v,b.val,a.val]
    apply BitVec.eq_of_toNat_eq
    rw [wordCount,wordValue (by omega)]
    simp only [decide_eq_true_eq]; split <;> simp only [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      show 2^18 = (262144:Nat) by decide,show (262144:Word).toNat = 262144 from rfl] at * <;> omega
  · intro j j0 j12 j15
    rw [f.other j j12,e.other j j15,d.other j j15,c.regs,b.other j j0,a.other j j0]

structure WrLocals (m : Ram) (sp : Word) (i : Slot) (src : Word) : Prop where
  space : Space m sp 9
  stride : Contains m (localAt sp 1) (num (8296*i.val))
  size : Contains m (localAt sp 5) (inodeAt i+8)
  input : Contains m (localAt sp 7) src

private theorem WrLocals.keep (s : WrLocals (r.state k).cpu.external sp i w)
    (fl : Flow r k l (localMask sp d)) (ok : d=2 ∨ d=3 ∨ d=4 ∨ d=6 ∨ d=8 ∨ d=9) :
    WrLocals (r.state l).cpu.external sp i w :=
  ⟨flowSpace fl s.space,keepLocal s.space fl s.stride (by omega),
    keepLocal s.space fl s.size (by omega),keepLocal s.space fl s.input (by omega)⟩

private theorem WrLocals.still (s : WrLocals (r.state k).cpu.external sp i w)
    (st : Still r k l) : WrLocals (r.state l).cpu.external sp i w :=
  ⟨s.space.move (fun _ c => c.transport st.frame),s.stride.move st.frame,s.size.move st.frame,
    s.input.move st.frame⟩

structure WrStored (m : Ram) (sp off len limit : Word) : Prop where
  offset : Contains m (localAt sp 3) off
  count : Contains m (localAt sp 2) len
  maxWords : Contains m (localAt sp 8) limit

private theorem WrStored.above {v : Word} {m' : Ram} (s : WrStored m sp off len v)
    (room : Space m sp 9) (h : Pipes.Above m' m (sp-72)) :
    WrStored m' sp off len v := by
  have a := localLoc (d:=3) room (by decide) (by decide)
  have b := localLoc (d:=2) room (by decide) (by decide)
  have c := localLoc (d:=8) room (by decide) (by decide)
  have e : (sp-72).toNat+72 = sp.toNat := localLoc (d:=9) room (by decide) (by decide)
  exact ⟨s.offset.above (by omega) h,s.count.above (by omega) h,s.maxWords.above (by omega) h⟩

private theorem WrStored.keep {v : Word} (s : WrStored (r.state k).cpu.external sp off len v)
    (room : Space (r.state k).cpu.external sp 9) (fl : Flow r k l (localMask sp d)) (ok : d=4 ∨ d=6) :
    WrStored (r.state l).cpu.external sp off len v :=
  ⟨keepLocal room fl s.offset (by omega),keepLocal room fl s.count (by omega),
    keepLocal room fl s.maxWords (by omega)⟩

structure WrCursor (r : KernelRun) (l : Nat) (root sp : Word) (i : Slot)
    (src off len : Word) (d : Nat) : Prop where
  pc : Reached r l root 0x2035cb
  locals : WrLocals (r.state l).cpu.external sp i src
  stored : WrStored (r.state l).cpu.external sp off len (reg (stage r l) 15)
  ptr : reg (stage r l) 4 = sp-72
  bp : reg (stage r l) 5 = sp+40
  bx : reg (stage r l) 3 = off
  count : reg (stage r l) 14 = len
  done : reg (stage r l) 12 = num d
  limit : reg (stage r l) 15 = num (wordCount (r.state l).cpu.external)

theorem ramfs_write_init_tail {P : Word → Prop} (o : Ordinary r) (s : WriteSetup r k l root ret off len i 0x20353f P)
    (tables : LiveTables (r.state k).cpu.external) :
    WrCursor r (l+13) root (reg (stage r (k+7)) 4) i (reg (stage r k) 2) off len 0 ∧
    Flow r l (l+13) (StackPart (reg (stage r (k+7)) 4)) := by
  let sp := reg (stage r (k+7)) 4
  have a : Changed r l root 0x203543 0 (num (8296*i.val)) := by
    rw [←s.stride.value]
    exact Trap.load64Step o s.pc 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0 (by constructor; decide; decide; kernel_rfl)
      (by change reg (stage r l) 5 + (0xd0#8).signExtend 64 = _
          rw [s.bp,localAt,BitVec.add_assoc,BitVec.sub_eq_add_neg]; exact congrArg (sp + ·) (by decide))
      s.stride.writable.toBacked
  have b : Changed r (l+1) root 0x20354a 0 (reg (stage r (l+1)) 0 + num 0x222ae8) :=
    lea64Step o a.dest 0x48 (by decide) 0 (.base 0 (.d32 0x222ae8)) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have addr : reg (stage r (l+2)) 0 = inodeAt i+8 := by
    change _ = inodeAt i + num 8
    rw [b.val,a.val,inodeAt,num_add,num_add]; exact congrArg num (by omega)
  have pre := a.still.trans b.still
  have first : Flow r l (l+2) (StackPart sp) := .plain pre
  have room := flowSpace first (flowSpace s.flow s.start.saved.stack.free)
  have bp : reg (stage r (l+2)) 5 = sp+40 := by rw [b.other 5 (by decide),a.other 5 (by decide),s.bp]
  obtain ⟨c,rc,fc,wc⟩ := stash o b.dest room 5 (by decide) (by decide) 0x48 (by decide) rfl rfl 0 0xb0 (by constructor; decide; decide; kernel_rfl)
    (by rw [bp,localAt,BitVec.add_assoc,BitVec.sub_eq_add_neg]; exact congrArg (sp + ·) (by decide))
  have loc : WrLocals (r.state (l+3)).cpu.external sp i (reg (stage r k) 2) :=
    ⟨flowSpace fc room,keepLocal room fc (s.stride.move pre.frame) (by decide),
      by rw [←addr]; exact wc,keepLocal room fc (s.src.move pre.frame) (by decide)⟩
  have flow := first.trans (fc.allow (localFrame room (by decide) (by decide)))
  obtain ⟨p9,st,lim,z,regs⟩ := wrLimit o c (((tables.flow s.start.saved.flow).flow s.flow).flow flow)
  have l9 := loc.still st
  have rb : reg (stage r (l+9)) 5 = sp+40 := by
    rw [regs 5 (by decide) (by decide) (by decide),rc,bp]
  obtain ⟨x,rx,fx,wx⟩ := stash o p9 l9.space 3 (by decide) (by decide) 0x48 (by decide) rfl rfl 3 0xc0 (by constructor; decide; decide; kernel_rfl)
    (by rw [rb,localAt,BitVec.add_assoc,BitVec.sub_eq_add_neg]; exact congrArg (sp + ·) (by decide))
  have l10 := l9.keep fx (by decide)
  obtain ⟨y,ry,fy,wy⟩ := stash o x l10.space 2 (by decide) (by decide) 0x4c (by decide) rfl rfl 6 0xc8 (by constructor; decide; decide; kernel_rfl)
    (by rw [rx,rb,localAt,BitVec.add_assoc,BitVec.sub_eq_add_neg]; exact congrArg (sp + ·) (by decide))
  have l11 := l10.keep fy (by decide)
  obtain ⟨v,rv,fv,wv⟩ := stash o y l11.space 8 (by decide) (by decide) 0x4c (by decide) rfl rfl 7 0x98 (by constructor; decide; decide; kernel_rfl)
    (by rw [ry,rx,rb,localAt,BitVec.add_assoc,BitVec.sub_eq_add_neg]; exact congrArg (sp + ·) (by decide))
  have g := jump8 o v 0x51 (by constructor; decide; decide; kernel_rfl) (by decide)
  have tail : Flow r (l+3) (l+13) (StackPart sp) :=
    ((((Flow.plain st).trans (fx.allow (localFrame l9.space (by decide) (by decide)))).trans
      (fy.allow (localFrame l10.space (by decide) (by decide)))).trans
      (fv.allow (localFrame l11.space (by decide) (by decide)))).trans (.plain g.still)
  have endRegs (j : BitVec 5) : reg (stage r (l+13)) j = reg (stage r (l+9)) j := by rw [g.regs,rv,ry,rx]
  have keep (j : BitVec 5) (j0 : j ≠ 0) (j12 : j ≠ 12) (j15 : j ≠ 15) :
      reg (stage r (l+13)) j = reg (stage r l) j := by
    rw [endRegs,regs j j0 j12 j15,rc,b.other j j0,a.other j j0]
  have stored : WrStored (r.state (l+13)).cpu.external sp off len (reg (stage r (l+13)) 15) := by
    have h3 : reg (stage r (l+9)) 3 = off := by
      rw [←endRegs,keep 3 (by decide) (by decide) (by decide),s.offset]
    have h14 : reg (stage r (l+10)) 14 = len := by
      rw [rx,←endRegs,keep 14 (by decide) (by decide) (by decide),s.count]
    refine ⟨?_,?_,?_⟩
    · rw [←h3]; exact (keepLocal l11.space fv (keepLocal l10.space fy wx (by decide)) (by decide)).move g.still.frame
    · rw [←h14]; exact (keepLocal l11.space fv wy (by decide)).move g.still.frame
    · rw [g.regs,rv]; exact wv.move g.still.frame
  refine ⟨⟨g.dest,(l11.keep fv (by decide)).still g.still,stored,?_,(endRegs 5).trans rb,?_,?_,
    (endRegs 12).trans z,?_⟩,flow.trans tail⟩
  · rw [keep 4 (by decide) (by decide) (by decide),s.ptr]
  · rw [keep 3 (by decide) (by decide) (by decide),s.offset]
  · rw [keep 14 (by decide) (by decide) (by decide),s.count]
  · rw [endRegs,lim,wordCount,wordCount,stackLoad tail _ _ (by decide)]

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l u n j d off : Nat} {sp w p root ret : Word} {i : Slot} {m : Ram}

def wrRegs : List (BitVec 5) := [3,4,5,12,14,15]
def wrSlot (i : Slot) (pos : Nat) := inodeAt i+num (104+4*(pos/4096))

private theorem wrMaskOffset (o : Ordinary r) (h : Reached r k root 0x2035de) :
    Changed r k root 0x2035e5 10 ((lo (stage r k) 10 &&& 4095).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x2035e5
    (and_r32_imm32_rex_effect_step 0x2035de 0x41 0xe2 4095 (by decide) rfl rfl)
    (and_r32_imm32_rex_effect_exact 0x2035de 0x41 0xe2 4095 (by decide) rfl rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl

private theorem wrSlotOffset (o : Ordinary r) (h : Reached r k root 0x203601) :
    Changed r k root 0x203608 2 (reg (stage r k) 2 + num 0x222b48) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x203608
    (add_r64_imm32_effect_step 0x203601 0x48 0xc2 0x222b48 (by decide) rfl rfl)
    (add_r64_imm32_effect_exact 0x203601 0x48 0xc2 0x222b48 (by decide) rfl rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem wrGuard (o : Ordinary r) (s : WrCursor r l root sp i w (num off) (num n) d)
    (le : d ≤ n) (bound : off+n ≤ 8388608) :
    Reached r (l+3) root (if n ≤ d then 0x203771 else 0x2035d7) ∧ Still r l (l+3) ∧
    (∀ j, j ≠ 0 → reg (stage r (l+3)) j = reg (stage r l) j) ∧
    reg (stage r (l+3)) 0 = num (n-d) := by
  have a : Changed r l root 0x2035ce 0 (reg (stage r l) 14) :=
    mov64RRStep o s.pc 0x4c 0xf0 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨b,fl⟩ := sub64RR o a.dest 0x4c 0xe0 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have flag : cc (stage r (l+2)) 6 = decide (n ≤ d) := by
    rw [cc,fl,cmpLE]
    change decide ((reg (stage r (l+1)) 0).toNat ≤ (reg (stage r (l+1)) 12).toNat) = _
    rw [a.val,s.count,a.other 12 (by decide),s.done,wordValue (by omega),wordValue (by omega)]
  have c := cond32 o b.dest 6 0x19a _ flag (by constructor; decide; decide; kernel_rfl) (by decide)
  refine ⟨?_,(a.still.trans b.still).trans c.still,
    fun j ne => (c.regs j).trans ((b.other j ne).trans (a.other j ne)),?_⟩
  · split
    · rename_i done; rw [decide_eq_true done] at c; exact c.dest
    · rename_i more; rw [decide_eq_false more] at c; exact c.dest
  · have v : reg (stage r (l+2)) 0 = reg (stage r (l+1)) 0 - reg (stage r (l+1)) 12 := b.val
    rw [c.regs,v,a.val,s.count,a.other 12 (by decide),s.done,numSub (by omega) le]

theorem WrCursor.stop (s : WrCursor r l root (reg (stage r (k+7)) 4) i w (num off) (num n) n)
    (o : Ordinary r) (bound : off+n ≤ 8388608) (saved : Saved r k root ret .wr 9)
    (fl : Flow r (k+7) l (WriteKernelMask (reg (stage r (k+7)) 4))) :
    WriteStop r k (l+3) root ret i off n ∧ Still r l (l+3) := by
  obtain ⟨pc,st,keep,_⟩ := wrGuard o s (Nat.le_refl _) bound
  rw [ite_eq_left (Nat.le_refl _)] at pc
  refine ⟨⟨saved,pc,fl.trans (.plain st),(keep 4 (by decide)).trans s.ptr,?_,
    (keep 3 (by decide)).trans s.bx,(keep 12 (by decide)).trans s.done⟩,st⟩
  rw [keep 5 (by decide),s.bp,BitVec.add_assoc]
  rw [show reg (stage r (k+7)) 4 + (40 + (0xb0#8).signExtend 64) = localAt (reg (stage r (k+7)) 4) 5 by
    rw [localAt,BitVec.sub_eq_add_neg]; exact congrArg (reg (stage r (k+7)) 4 + ·) (by decide)]
  exact s.locals.size.move st.frame

private theorem wrChunk (o : Ordinary r) (s : WrCursor r l root sp i w (num off) (num n) d)
    (lt : d < n) (bound : off+n ≤ 8388608) :
    Reached r (l+11) root 0x2035f9 ∧ Still r l (l+11) ∧
    (∀ j, j ∈ wrRegs → reg (stage r (l+11)) j = reg (stage r l) j) ∧
    reg (stage r (l+11)) 1 = num ((off+d)/4096) ∧
    reg (stage r (l+11)) 10 = num ((off+d)%4096) ∧
    reg (stage r (l+11)) 13 = num (chunk (off+d) (n-d)) := by
  obtain ⟨pc,st,keep,left⟩ := wrGuard o s (by omega) bound
  rw [ite_eq_right (Nat.not_le_of_lt lt)] at pc
  have a : Changed r (l+3) root 0x2035db 1
      (reg (stage r (l+3)) 12 + (reg (stage r (l+3)) 3 <<< 0) + 0) :=
    lea64Step o pc 0x49 (by decide) 1 (.sib 12 (some 3) 0 .none) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have pos : reg (stage r (l+4)) 1 = num (off+d) := by
    rw [a.val,keep 12 (by decide),keep 3 (by decide),s.done,s.bx]; simp [num_add,Nat.add_comm]
  have b : Changed r (l+4) root 0x2035de 10 ((lo (stage r (l+4)) 1).setWidth 64) :=
    mov32RRRexStep o a.dest 0x41 0xca (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have c := wrMaskOffset o b.dest
  have idx : reg (stage r (l+6)) 10 = num ((off+d)%4096) := by
    rw [c.val,lo,b.val,lo_of_setWidth64,lo,pos,pageOffset _ (by omega)]
  have e : Changed r (l+6) root 0x2035eb 13 (num 4096) :=
    (highConstant o c.dest 0xbd (by unfold MovImmOpcode; decide) 4096 (by constructor; decide; decide; kernel_rfl)).1
  obtain ⟨f,_⟩ := sub64RR o e.dest 0x4d 0xd5 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have room : reg (stage r (l+8)) 13 = num (4096-(off+d)%4096) := by
    have v : reg (stage r (l+8)) 13 = reg (stage r (l+7)) 13 - reg (stage r (l+7)) 10 := f.val
    rw [v,e.val,e.other 10 (by decide),idx,numSub (by decide) (by omega)]
  have rest : reg (stage r (l+8)) 0 = num (n-d) := by
    rw [f.other 0 (by decide),e.other 0 (by decide),c.other 0 (by decide),
      b.other 0 (by decide),a.other 0 (by decide),left]
  obtain ⟨g,fl⟩ := cmp64RRStep o f.dest 0x49 0xc5 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have flag : cc (stage r (l+9)) 3 = !decide (4096-(off+d)%4096 < n-d) := by
    rw [cc,fl,condHolds_3]
    change (!decide ((reg (stage r (l+8)) 13).toNat < (reg (stage r (l+8)) 0).toNat)) = _
    rw [room,rest,wordValue (by omega),wordValue (by omega)]
  have h : Changed r (l+9) root 0x2035f5 13
      (if cc (stage r (l+9)) 3 then reg (stage r (l+9)) 0 else reg (stage r (l+9)) 13) :=
    cmov64 o g.dest 3 0x4c 0xe8 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have z : Changed r (l+10) root 0x2035f9 1 (reg (stage r (l+10)) 1 >>> 12) :=
    (Trap.shr64Imm8Step o h.dest 0x48 0xe9 12 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)).1
  refine ⟨z.dest,(((((((st.trans a.still).trans b.still).trans c.still).trans e.still).trans
      f.still).trans g.still).trans h.still).trans z.still,?_,?_,?_,?_⟩
  · intro j hj
    have ne : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 10 ∧ j ≠ 13 :=
      (by decide +kernel : ∀ j, j ∈ wrRegs → j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 10 ∧ j ≠ 13) j hj
    rw [z.other j ne.2.1,h.other j ne.2.2.2,g.regs,f.other j ne.2.2.2,e.other j ne.2.2.2,
      c.other j ne.2.2.1,b.other j ne.2.2.1,a.other j ne.2.1,keep j ne.1]
  · rw [z.val,h.other 1 (by decide),g.regs,f.other 1 (by decide),e.other 1 (by decide),
      c.other 1 (by decide),b.other 1 (by decide),pos,numShr _ _ (by omega)]
  · rw [z.other 10 (by decide),h.other 10 (by decide),g.regs,f.other 10 (by decide),
      e.other 10 (by decide),idx]
  · rw [z.other 13 (by decide),h.val,flag,g.regs,g.regs,rest,room]
    by_cases small : 4096-(off+d)%4096 < n-d
    · rw [decide_eq_true small,chunk,Nat.min_eq_left (by omega)]; rfl
    · rw [decide_eq_false small,chunk,Nat.min_eq_right (by omega)]; rfl

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l u n j d off pos b t : Nat} {sp w p root ret : Word} {i : Slot} {m : Ram}

structure WrPrepared (r : KernelRun) (k : Nat) (root sp : Word) (i : Slot) (w : Word)
    (off n d b : Nat) : Prop where
  pc : Reached r k root (if b = 0 then 0x203616 else 0x203580)
  locals : WrLocals (r.state k).cpu.external sp i w
  stored : WrStored (r.state k).cpu.external sp (num off) (num n) (reg (stage r k) 15)
  ptr : reg (stage r k) 4 = sp-72
  bp : reg (stage r k) 5 = sp+40
  bx : reg (stage r k) 3 = num off
  count : reg (stage r k) 14 = num n
  done : reg (stage r k) 12 = num d
  limit : reg (stage r k) 15 = num (wordCount (r.state k).cpu.external)
  slot : reg (stage r k) 2 = wrSlot i (off+d)
  start : reg (stage r k) 10 = num ((off+d)%4096)
  chunkSize : reg (stage r k) 13 = num (chunk (off+d) (n-d))
  block : blockNo (r.state k).cpu.external i ((off+d)/4096) = b

theorem wr_prepare (o : Ordinary r) (s : WrCursor r l root sp i w (num off) (num n) d)
    (lt : d < n) (bound : off+n ≤ 8388608) (live : Resident (r.state l).cpu.external) :
    WrPrepared r (l+16) root sp i w off n d (blockNo (r.state l).cpu.external i ((off+d)/4096)) ∧
    Still r l (l+16) := by
  obtain ⟨pc,st,keep,cx,idx,count⟩ := wrChunk o s lt bound
  have stride := s.locals.stride.move st.frame
  have a : Changed r (l+11) root 0x2035fd 0 (num (8296*i.val)) := by
    rw [←stride.value]
    exact Trap.load64Step o pc 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0 (by constructor; decide; decide; kernel_rfl)
      (by change reg (stage r (l+11)) 5 + (0xd0#8).signExtend 64 = _
          rw [keep 5 (by decide),s.bp,localAt,BitVec.add_assoc,BitVec.sub_eq_add_neg]
          exact congrArg (sp + ·) (by decide)) stride.writable.toBacked
  have b : Changed r (l+12) root 0x203601 2
      (reg (stage r (l+12)) 0 + (reg (stage r (l+12)) 1 <<< 2) + 0) :=
    lea64Step o a.dest 0x48 (by decide) 2 (.sib 0 (some 1) 2 .none) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have c := wrSlotOffset o b.dest
  have pre := ((st.trans a.still).trans b.still).trans c.still
  have ib := i.isLt
  have loc := inodeAt_val i
  let slot := wrSlot i (off+d)
  have ha : slot.toNat = (inodeAt i).toNat + (104 + 4*((off+d)/4096)) := Pipes.small_add (by omega)
  have eq : reg (stage r (l+12)) 0 + (reg (stage r (l+12)) 1 <<< 2) + num 0x222b48 = slot := by
    rw [a.val,a.other 1 (by decide),cx,numShl _ _ (by omega)]
    unfold slot wrSlot inodeAt
    rw [num_add,num_add,num_add]
    exact congrArg num (by omega)
  have dx : reg (stage r (l+14)) 2 = slot := by rw [c.val,b.val]; simpa using eq
  obtain ⟨e,fl⟩ := cmpMem32LowStep o c.dest (.sib 0 (some 1) 2 (.d32 0x222b48))
    (by decide) rfl rfl 0 (by constructor; decide; decide; kernel_rfl) (a:=slot)
    (by change reg (stage r (l+14)) 0 + (reg (stage r (l+14)) 1 <<< 2) + num 0x222b48 = slot
        rw [c.other 0 (by decide),c.other 1 (by decide),b.other 0 (by decide),b.other 1 (by decide),eq])
    ((live.flow (P:=StackPart sp) (.plain pre)).backed (by omega) (by omega))
  let v := memLoad (r.state l).cpu.external slot 32
  have flag : cc (stage r (l+15)) 5 = !decide (v.toNat = 0) := by
    rw [cc,fl,condHolds_5,cmpSpec_ZF,stillMemLoadEq pre _ _ (by omega)]
    change (!decide (v = 0)) = _
    simp
    exact ⟨fun eq => by rw [eq]; rfl,fun eq => BitVec.eq_of_toNat_eq eq⟩
  have g := cond32 o e.dest 5 0xffffff6a _ flag (by constructor; decide; decide; kernel_rfl) (by decide)
  have all := (pre.trans e.still).trans g.still
  have last (j : BitVec 5) (j0 : j ≠ 0) (j2 : j ≠ 2) :
      reg (stage r (l+16)) j = reg (stage r (l+11)) j := by
    rw [g.regs,e.regs,c.other j j2,b.other j j2,a.other j j0]
  have saved (j : BitVec 5) (hj : j ∈ wrRegs) : reg (stage r (l+16)) j = reg (stage r l) j := by
    have ne : j ≠ 0 ∧ j ≠ 2 := (by decide +kernel : ∀ j, j ∈ wrRegs → j ≠ 0 ∧ j ≠ 2) j hj
    exact (last j ne.1 ne.2).trans (keep j hj)
  have store : WrStored (r.state (l+16)).cpu.external sp (num off) (num n) (reg (stage r (l+16)) 15) := by
    rw [saved 15 (by decide)]
    exact s.stored.above s.locals.space (fun x _ hi => all.frame x hi)
  refine ⟨⟨?_,s.locals.still all,store,(saved 4 (by decide)).trans s.ptr,(saved 5 (by decide)).trans s.bp,
    (saved 3 (by decide)).trans s.bx,(saved 14 (by decide)).trans s.count,
    (saved 12 (by decide)).trans s.done,?_,?_,(last 10 (by decide) (by decide)).trans idx,
    (last 13 (by decide) (by decide)).trans count,?_⟩,all⟩
  · change Reached _ _ _ (if v.toNat = 0 then _ else _)
    split
    · rename_i z; rw [decide_eq_true z] at g; exact g.dest
    · rename_i nz; rw [decide_eq_false nz] at g; exact g.dest
  · rw [saved 15 (by decide),s.limit,wordCount,wordCount,stillMemLoadEq all _ _ (by decide)]
  · rw [g.regs,e.regs,dx]
  · change (memLoad _ slot 32).toNat = _
    rw [stillMemLoadEq all _ _ (by omega)]
    rfl

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l u n j d off pos b t : Nat} {sp w p root ret : Word} {i : Slot} {m : Ram}

private theorem wrShift (o : Ordinary r) (h : Reached r k root 0x203584) :
    Changed r k root 0x203588 0 (reg (stage r k) 0 <<< 12) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x203588
    (shl_r64_imm8_effect_step 0x203584 0x48 0xe0 12 (by decide) rfl rfl)
    (shl_r64_imm8_effect_exact 0x203584 0x48 0xe0 12 (by decide) rfl rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem wrPoolBase (o : Ordinary r) (h : Reached r k root 0x203588)
    (rd : Backed (r.state k).cpu.external 0x20d000 8) :
    Changed r k root 0x20358f 0 (reg (stage r k) 0 + pool (r.state k).cpu.external) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x20358f
    (add_r64_m64_effect_step_data 0x203588 0x48 (by decide) 0 (.rip 0x9a71) (by decide) rfl rfl)
    (add_r64_m64_effect_exact_data 0x203588 0x48 (by decide) 0 (.rip 0x9a71) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ (by constructor; decide; decide; kernel_rfl) rfl rfl
  have val : reg t 0 = reg (stage r k) 0 + memLoad (stage r k).external 0x20d000 64 := e.writes
  rw [Backed.load (n:=64) rd,stage_ram] at val
  exact Fetched.change step o val fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem wrDirect (o : Ordinary r) (h : Reached r k root 0x203596) :
    Changed r k root 0x2035a0 2 Direct.directOffset := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x2035a0
    (mov_r64_imm64_effect_step 0x203596 0x48 0xba (by decide)
      (by unfold MovImmOpcode; decide) 0xffff800000000000)
    (mov_r64_imm64_effect_exact 0x203596 0x48 0xba (by decide)
      (by unfold MovImmOpcode; decide) 0xffff800000000000)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

variable {io : KernelBuffer}

private theorem wrAddress (o : Ordinary r) (s : WrPrepared r l root sp i io.base off n d b)
    (lt : d < n) (bound : off+n ≤ 8388608) (cap : n ≤ 8388608)
    (live : Resident (r.state l).cpu.external) (pages : ReadPool (r.state l).cpu.external)
    (nz : b ≠ 0) (ok : b ≤ capacity (r.state l).cpu.external) :
    Reached r (l+14) root 0x2035b9 ∧ Still r l (l+14) ∧
    (∀ j, j ∈ 13 :: wrRegs → reg (stage r (l+14)) j = reg (stage r l) j) ∧
    reg (stage r (l+14)) 7 = Direct.virtualAt (pageSrc (r.state l).cpu.external b (off+d) 0) ∧
    reg (stage r (l+14)) 6 = Direct.virtualAt (pageDst io d 0) ∧
    reg (stage r (l+14)) 2 = num (chunk (off+d) (n-d)) := by
  have pc := s.pc
  rw [ite_eq_right nz] at pc
  have ib := i.isLt
  have loc := inodeAt_val i
  let slot := wrSlot i (off+d)
  have ha : slot.toNat = (inodeAt i).toNat + (104 + 4*((off+d)/4096)) := Pipes.small_add (by omega)
  have a : Changed r l root 0x203582 0 (num (ramReadU32 (r.state l).cpu.external slot).toNat) :=
    Dispatch.load32LowStep o pc 0 (.base 2 .none) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
      (by change reg (stage r l) 2 + 0 = _; rw [s.slot]; exact BitVec.add_zero _)
      (live.backed (by omega) (by omega))
  have av : reg (stage r (l+1)) 0 = num b := by
    rw [a.val,←s.block,num_word_eq_memLoad32]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,num,BitVec.toNat_ofNat]
    rfl
  obtain ⟨c,_⟩ := dec32Step o a.dest 0xc8 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have e := wrShift o c.dest
  have first := (a.still.trans c.still).trans e.still
  have f := wrPoolBase o e.dest (bootLoad (io:=io) (n:=0) (base:=sp) (.plain first) pages)
  let pa := blockAddr (r.state l).cpu.external b 0
  have small : b < 2^32 := by unfold capacity wordCount at ok; omega
  have addr : reg (stage r (l+4)) 0 = pa := by
    have v : reg (stage r (l+2)) 0 = ((lo (stage r (l+1)) 0 - 1).setWidth 64) := c.val
    rw [f.val,e.val,v,lo,av,decBlock b nz small,numShl _ _ (by omega),
      pool,stillMemLoadEq first _ _ (by decide),BitVec.add_comm]
    unfold pa blockAddr pool
    rw [show 2^12 = (4096:Nat) by decide,Nat.add_zero]
  have g : Changed r (l+4) root 0x203592 1 (reg (stage r (l+4)) 0) :=
    mov64RRStep o f.dest 0x48 0xc1 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have h : Changed r (l+5) root 0x203596 1 (reg (stage r (l+5)) 1 >>> 32) :=
    (Trap.shr64Imm8Step o g.dest 0x48 0xe9 32 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)).1
  have v := wrDirect o h.dest
  have u : Changed r (l+7) root 0x2035a4 7 (reg (stage r (l+7)) 0 + (reg (stage r (l+7)) 2 <<< 0) + 0) :=
    lea64Step o v.dest 0x48 (by decide) 7 (.sib 0 (some 2) 0 .none) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨x,z,_⟩ := test64SelfStep o u.dest 0x48 0xc9 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have flag : cc (stage r (l+9)) 4 = false := by
    change cc _ 4 = decide (reg (stage r (l+8)) 1 = 0) at z
    rw [z,u.other 1 (by decide),v.other 1 (by decide),h.val,g.val,addr]
    exact decide_eq_false (addrShift _ _ (pages.pages b nz ok 0 (by decide)).1)
  have y : Changed r (l+9) root 0x2035ab 7
      (if cc (stage r (l+9)) 4 then reg (stage r (l+9)) 0 else reg (stage r (l+9)) 7) :=
    cmov64 o x.dest 4 0x48 0xf8 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have v1 : Changed r (l+10) root 0x2035ae 7 (reg (stage r (l+10)) 7 + reg (stage r (l+10)) 10) :=
    add64 o y.dest 0x4c 0xd7 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have pre := (((((((first.trans f.still).trans g.still).trans h.still).trans v.still).trans
    u.still).trans x.still).trans y.still).trans v1.still
  have keep (j : BitVec 5) (j0 : j ≠ 0) (j1 : j ≠ 1) (j2 : j ≠ 2) (j7 : j ≠ 7) :
      reg (stage r (l+10)) j = reg (stage r l) j := by
    rw [y.other j j7,x.regs,u.other j j7,v.other j j2,h.other j j1,g.other j j1,
      f.other j j0,e.other j j0,c.other j j0,a.other j j0]
  have v2 : Changed r (l+11) root 0x2035b2 0 io.base := by
    have src := s.locals.input.move pre.frame
    rw [←src.value]
    exact Trap.load64Step o v1.dest 0x48 (by decide) (.base 5 (.d8 0xa0)) (by decide) rfl rfl 0 (by constructor; decide; decide; kernel_rfl)
      (by change reg (stage r (l+11)) 5 + (0xa0#8).signExtend 64 = _
          rw [v1.other 5 (by decide),keep 5 (by decide) (by decide) (by decide) (by decide),s.bp,
            localAt,BitVec.add_assoc,BitVec.sub_eq_add_neg]
          exact congrArg (sp + ·) (by decide)) src.writable.toBacked
  have v3 : Changed r (l+12) root 0x2035b6 6
      (reg (stage r (l+12)) 0 + (reg (stage r (l+12)) 12 <<< 0) + 0) :=
    lea64Step o v2.dest 0x4a (by decide) 6 (.sib 0 (some 12) 0 .none) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have v4 : Changed r (l+13) root 0x2035b9 2 (reg (stage r (l+13)) 13) :=
    mov64RRStep o v3.dest 0x4c 0xea (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have regs (j : BitVec 5) (hj : j ∈ 13 :: wrRegs) : reg (stage r (l+13)) j = reg (stage r l) j := by
    have ne := (by decide +kernel : ∀ j, j ∈ 13 :: wrRegs → j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 6 ∧ j ≠ 7) j hj
    rw [v3.other j ne.2.2.2.1,v2.other j ne.1,v1.other j ne.2.2.2.2,
      keep j ne.1 ne.2.1 ne.2.2.1 ne.2.2.2.2]
  refine ⟨v4.dest,((pre.trans v2.still).trans v3.still).trans v4.still,?_,?_,?_,?_⟩
  · intro j hj
    exact (v4.other j ((by decide +kernel : ∀ j, j ∈ 13 :: wrRegs → j ≠ 2) j hj)).trans (regs j hj)
  · have high := (pages.pages b nz ok ((off+d)%4096) (by omega)).1
    rw [v4.other 7 (by decide),v3.other 7 (by decide),v2.other 7 (by decide),v1.val,
      keep 10 (by decide) (by decide) (by decide) (by decide),s.start,
      y.val,flag,ite_eq_right (by decide),x.regs,u.val,v.val,v.other 0 (by decide),
      h.other 0 (by decide),g.other 0 (by decide),addr,Direct.virtualAt,pageSrc,Nat.add_zero,
      ite_eq_right (by intro lt; omega)]
    simp only [BitVec.shiftLeft_zero,show pa + Direct.directOffset + (0:Word) = pa+Direct.directOffset from BitVec.add_zero _]
    rw [BitVec.add_assoc,BitVec.add_comm Direct.directOffset,←BitVec.add_assoc]
    unfold pa
    rw [blockPlus,Nat.zero_add]
  · have := io.high
    have loc0 : (pageDst io d 0).toNat = io.base.toNat+(d+0) := byteLoc (io:=io) (by omega)
    rw [v4.other 6 (by decide),v3.val,v2.val,v2.other 12 (by decide),v1.other 12 (by decide),
      keep 12 (by decide) (by decide) (by decide) (by decide),s.done,
      Direct.virtualAt,ite_eq_left (by omega),pageDst,Nat.add_zero]
    simp [KernelBuffer.byte,num]
  · rw [v4.val,regs 13 (by decide),s.chunkSize]

end Ramfs

namespace Ramfs
variable {io : KernelBuffer}
variable {r : KernelRun} {k l u n j d off pos b t : Nat} {sp w p root ret : Word} {i : Slot} {m : Ram}

private theorem cancelBase {x y z : Word} (h : x+y = x+z) : y = z := by
  have eq := congrArg (· - x) h
  rw [BitVec.add_comm x y,BitVec.add_comm x z,BitVec.add_sub_cancel,BitVec.add_sub_cancel] at eq
  exact eq

private theorem pageBatchBack (p : ReadPool m) (nz : b ≠ 0) (ok : b ≤ capacity m)
    (buf : Clearable m io.base n) (sub : d+t ≤ n) (cap : n ≤ 8388608)
    (fit : pos%4096+t ≤ 4096) :
    Direct.BufferBatch m (pageDst io d) (pageSrc m b pos) t := by
  have orig := pageBatch (io:=io) p nz ok buf sub cap fit
  refine ⟨orig.target,orig.source,fun i hi j hj eq => orig.separate j hj i hi eq.symm,?_⟩
  intro i hi j hj eq
  unfold pageSrc at eq
  rw [←blockPlus,←blockPlus] at eq
  have e := congrArg BitVec.toNat (cancelBase eq)
  rw [wordValue (by omega),wordValue (by omega)] at e
  exact e

private theorem wrAdvance (o : Ordinary r) (pc : Reached r k root 0x2035be)
    (done : reg (stage r k) 12 = num d) (cnt : reg (stage r k) 13 = num t) :
    Reached r (k+4) root 0x2035cb ∧ Still r k (k+4) ∧ reg (stage r (k+4)) 12 = num (d+t) ∧
    (∀ j, j ≠ 0 → j ≠ 12 → reg (stage r (k+4)) j = reg (stage r k) j) := by
  have a : Changed r k root 0x2035c1 12 (reg (stage r k) 12 + reg (stage r k) 13) :=
    add64 o pc 0x4d 0xec (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have c : Changed r (k+1) root 0x2035c3 0 0 := xor32SelfStep o a.dest 0xc0 rfl rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨f,z⟩ := test32SelfStep o c.dest 0xc0 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have flag : cc (stage r (k+3)) 5 = false := by
    change cc _ 4 = decide (lo (stage r (k+2)) 0 = 0) at z
    rw [cc,condHolds_5,←condHolds_4,←cc,z,lo,c.val]; rfl
  have g := cond32 o f.dest 5 0x1a6 _ flag (by constructor; decide; decide; kernel_rfl) (by decide)
  refine ⟨g.dest,((a.still.trans c.still).trans f.still).trans g.still,?_,?_⟩
  · rw [g.regs,f.regs,c.other 12 (by decide),a.val,done,cnt,num_add]
  · intro j j0 j12; rw [g.regs,f.regs,c.other j j0,a.other j j12]

private theorem WrLocals.above {P : Word → Prop} (s : WrLocals (r.state k).cpu.external sp i w)
    (f : Flow r k l P) (h : Pipes.Above (r.state l).cpu.external (r.state k).cpu.external (sp-72)) :
    WrLocals (r.state l).cpu.external sp i w := by
  have a := localLoc (d:=1) s.space (by decide) (by decide)
  have c := localLoc (d:=5) s.space (by decide) (by decide)
  have d := localLoc (d:=7) s.space (by decide) (by decide)
  have e : (sp-72).toNat+72 = sp.toNat := localLoc (d:=9) s.space (by decide) (by decide)
  exact ⟨flowSpace f s.space,s.stride.above (by omega) h,s.size.above (by omega) h,
    s.input.above (by omega) h⟩

theorem wr_allocated (o : Ordinary r) (s : WrPrepared r l root sp i io.base off n d b)
    (lt : d < n) (bound : off+n ≤ 8388608) (cap : n ≤ 8388608)
    (live : Resident (r.state l).cpu.external) (pages : ReadPool (r.state l).cpu.external)
    (nz : b ≠ 0) (ok : b ≤ capacity (r.state l).cpu.external)
    (buf : Clearable (r.state l).cpu.external io.base n)
    (map : Direct.Mapped r l root) (room : Space (r.state l).cpu.external (sp-72) 2) :
    let t := chunk (off+d) (n-d)
    ∃ u, WrCursor r u root sp i io.base (num off) (num n) (d+t) ∧
      Direct.Moved r l u (pageDst io d) (pageSrc (r.state l).cpu.external b (off+d)) t (StackPart (sp-72)) := by
  let t := chunk (off+d) (n-d)
  obtain ⟨pos,le,fit⟩ := chunk_bounds (off+d) (by omega : 0 < n-d)
  have batch := pageBatchBack (io:=io) pages nz ok buf (d:=d) (by omega : d+t ≤ n) cap fit
  obtain ⟨pc,st,keep,di,si,dx⟩ := wrAddress (io:=io) o s lt bound cap live pages nz ok
  have pre : Flow r l (l+14) (StackPart (sp-72)) := .plain st
  obtain ⟨back,ptr,regs,moved⟩ := copyPage (wr:=true) o pc (map.keep st.high) (flowSpace pre room)
    ((keep 4 (by decide)).trans s.ptr) (batch.grow pre) di si dx pos (by omega)
  let u := l+14+(10+5*t)
  have hold (j : BitVec 5) (hj : j ∈ 13 :: wrRegs) (ne : j ≠ 4) : reg (stage r u) j = reg (stage r l) j :=
    (regs j ((by decide +kernel : ∀ j, j ∈ 13 :: wrRegs → j ≠ 4 → j ∉ Direct.copyClobbers) j hj ne)).trans
      (keep j hj)
  obtain ⟨last,tick,count,post⟩ := wrAdvance (t:=t) o back
    ((hold 12 (by decide) (by decide)).trans s.done) ((hold 13 (by decide) (by decide)).trans s.chunkSize)
  have lo : 0x1200000 ≤ (sp-72).toNat := (localCell (d:=9) s.locals.space (by decide) (by decide)).lo
  have hi : (sp-72).toNat ≤ 0x1600000 := by
    have := room.fst.hi
    have := Direct.stackBelow room.fst
    omega
  have mv := (moved.beforeBuffer batch pre hi).afterBuffer batch (.plain tick) hi
  have saved (j : BitVec 5) (hj : j ∈ ([3,5,14,15] : List (BitVec 5))) :
      reg (stage r (u+4)) j = reg (stage r l) j := by
    have good := (by decide +kernel : ∀ j, j ∈ ([3,5,14,15] : List (BitVec 5)) →
      j ≠ 0 ∧ j ≠ 12 ∧ j ∈ 13 :: wrRegs ∧ j ≠ 4) j hj
    exact (post j good.1 good.2.1).trans (hold j good.2.2.1 good.2.2.2)
  have store : WrStored (r.state (u+4)).cpu.external sp (num off) (num n) (reg (stage r (u+4)) 15) := by
    rw [saved 15 (by decide)]
    exact s.stored.above s.locals.space (mv.aboveBuffer batch lo)
  refine ⟨u+4,⟨last,s.locals.above mv.flow (mv.aboveBuffer batch lo),store,
    (post 4 (by decide) (by decide)).trans ptr,(saved 5 (by decide)).trans s.bp,
    (saved 3 (by decide)).trans s.bx,(saved 14 (by decide)).trans s.count,count,?_⟩,mv⟩
  rw [saved 15 (by decide),s.limit,wordCount,wordCount]
  have same : memLoad (r.state (u+4)).cpu.external 0x20d008 64 =
      memLoad (r.state l).cpu.external 0x20d008 64 := by
    apply flowMemLoadEq mv.flow _ _ (by decide)
    intro j hj bad
    have loc : ((0x20d008:Word)+BitVec.ofNat 64 j).toNat = 0x20d008+j :=
      Pipes.small_add (by change 0x20d008+j < 0x1600000; omega)
    rcases bad with stack|⟨v,hv,eq⟩
    · have := stack.1; omega
    · rw [eq] at loc
      have high := (batch.target.place v hv).bounds.1
      omega
  rw [same]

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l u n j d off pos b t : Nat} {sp w p root ret : Word} {i : Slot} {m m' : Ram}

def physicalAt (m : Ram) (i : Slot) (pos : Nat) :=
  blockAddr m (blockNo m i (pos/4096)) (pos%4096)

def gapBytes (m : Ram) (i : Slot) (off : Nat) (x : Word) : Prop :=
  let sz := fileSize m i
  let b := blockNo m i (sz/4096)
  2^32 ≤ x.toNat ∧ sz < off ∧ sz%4096 ≠ 0 ∧ b ≠ 0 ∧
  ∃ j < min off ((sz/4096+1)*4096)-sz, x = blockAddr m b (sz%4096+j)

def gapZeros (m m' : Ram) (i : Slot) (off : Nat) :=
  ∀ x, gapBytes m i off x → m'[x]? = some 0

private theorem blockInject {b' t' : Nat}
    (nz : b ≠ 0) (nz' : b' ≠ 0) (a : b ≤ capacity m) (a' : b' ≤ capacity m)
    (lt : t < 4096) (lt' : t' < 4096) (eq : blockAddr m b t = blockAddr m b' t') :
    b = b' ∧ t = t' := by
  unfold blockAddr at eq
  have h := congrArg BitVec.toNat (cancelBase eq)
  unfold capacity wordCount at a a'
  rw [wordValue (by omega),wordValue (by omega)] at h
  omega

private theorem payloadLoad {P : Word → Prop} (fl : Flow r k l P)
    (outside : ∀ x, P x → StackPart sp x ∨ 2^32 ≤ x.toNat)
    (a : Word) (bits : Nat) (bd : a.toNat+bits/8 ≤ 0x1200000) :
    memLoad (r.state l).cpu.external a bits = memLoad (r.state k).cpu.external a bits := by
  apply flowMemLoadEq fl _ _ (by omega)
  intro j hj bad
  have := Pipes.small_add (a:=a) (i:=j) (by omega)
  rcases outside _ bad with h|h
  · have := h.1; omega
  · omega

private theorem payloadPages {P : Word → Prop} (fl : Flow r k l P)
    (outside : ∀ x, P x → StackPart sp x ∨ 2^32 ≤ x.toNat)
    (pages : ReadPool (r.state k).cpu.external) :
    ReadPool (r.state l).cpu.external := by
  have pl : pool (r.state l).cpu.external = pool (r.state k).cpu.external :=
    payloadLoad fl outside _ _ (by decide)
  refine ⟨?_,?_⟩
  · refine ⟨pages.boot.lo,pages.boot.hi,fun j hj => fl.live _ (.inl ?_) (pages.boot.live j hj)⟩
    rw [Pipes.small_add (by change 0x20d000+j < 0x1600000; omega)]
    change 0x20d000+j < 0x1600000; omega
  · intro b nz small j hj
    rw [capacity,wordCount,payloadLoad fl outside _ _ (by decide)] at small
    have p := pages.pages b nz small j hj
    rw [blockAddr,pl]
    exact ⟨p.1,p.2.1,fl.live _ (.inr (.inr p.1)) p.2.2⟩

private theorem physicalAtChunk (m : Ram) (i : Slot) (lt : j < chunk (off+d) (n-d)) :
    physicalAt m i (off+(d+j)) =
      pageSrc m (blockNo m i ((off+d)/4096)) (off+d) j := by
  obtain ⟨a,c⟩ := within_chunk lt
  rw [physicalAt,←Nat.add_assoc,a,c]; rfl

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l u n j d off pos b t : Nat} {sp w p root ret : Word} {i : Slot} {m m' : Ram}

private theorem payloadOfBytes {source : Nat → Word}
    (eq : ∀ j < n, m'[physicalAt m' i (off+j)]? = m[source j]?) :
    PayloadPages m m' i source off 0 n := by
  suffices h : ∀ fuel d, n ≤ d+fuel → d ≤ n →
      PayloadPages m m' i source off d (n-d) by simpa using h n 0 (by omega) (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro d budget le
    rw [show n-d=0 by omega]
    exact .stop _
  | succ fuel ih =>
    intro d budget le
    by_cases done : d=n
    · rw [done,Nat.sub_self]; exact .stop _
    obtain ⟨h,sub,_⟩ := chunk_bounds (off+d) (n:=n-d) (by omega)
    refine .more d (n-d) (by omega) ?_ ?_
    · intro j hj
      have e := eq (d+j) (by omega)
      rw [physicalAtChunk m' i hj] at e
      exact congrArg (fun x : Option UInt8 => x.getD 0) e
    · rw [Nat.sub_sub]; exact ih _ (by omega) (by omega)

end Ramfs

namespace Direct
open X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
variable {r : KernelRun} {k : Nat} {s : Cpu} {root pa : Word}

section
variable [b : Bindings]

private theorem zeroOp {C : Prop} (h : At root s 0x206f00 C) (map : Enabled root s)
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
end

private theorem zeroStore (h : Reached r k root 0x206f00) (map : Mapped r k root)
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
  refine ⟨t,⟨⟨zeroOp h map ok addr,h.ready.afterStore byte ok.safe fix rfl,
    (afterStep_store_rip h.ready.toReady 4 pa byte next).trans
      (by unfold next s; rw [h.pc]; rfl),rfl,store_ram _ _ _,ok.silent _,fix⟩,?_⟩⟩
  intro j
  exact (AgreesExcept.afterStep_store s 4 pa byte next).agree (.reg j) (by simp) rfl

end Direct

namespace Ramfs
variable {r : KernelRun} {k l n : Nat} {m : Ram} {root ret p sp a dst v : Word}

structure HighClear (m : Ram) (dst : Word) (n : Nat) : Prop where
  lo : 2^32 ≤ dst.toNat
  hi : dst.toNat+n ≤ 2^38
  live : ∀ j < n, (m[dst+num j]?).isSome

private theorem HighClear.byte {j : Nat} (a : HighClear m dst n) (lt : j < n) :
    Direct.Upper m (dst+num j) := by
  have := a.lo
  have := a.hi
  have loc : (dst+num j).toNat = dst.toNat+j := by
    rw [BitVec.toNat_add,wordValue (by omega),Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega,by omega,a.live j lt⟩

private theorem HighClear.flow {P : Word → Prop} (a : HighClear (r.state k).cpu.external dst n)
    (f : Flow r k l P) : HighClear (r.state l).cpu.external dst n :=
  ⟨a.lo,a.hi,fun j hj => f.live _ (.inr (.inr (a.byte hj).lo)) (a.live j hj)⟩

private theorem align2 (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x66,0x90]) :
    Retained r k root (p+2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+2) (nop_66_effect_step p) (nop_66_effect_exact p) h.pc part rfl rfl
  exact Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl)

private def HighRange (dst : Word) (i n : Nat) (x : Word) :=
  dst.toNat + i ≤ x.toNat ∧ x.toNat < dst.toNat+n

private structure HighCleared (r : KernelRun) (k l : Nat) (root dst : Word) (i n : Nat) : Prop where
  dest : Reached r l root 0x206f0c
  keep : ∀ j, j ≠ 1 → reg (stage r l) j = reg (stage r k) j
  flow : Flow r k l (HighRange dst i n)
  zero : ∀ j, i ≤ j → j < n → (r.state l).cpu.external[dst+num j]? = some 0

private theorem highClearLoop {n i : Nat} (o : Ordinary r)
    (budget : Nat) (enough : n ≤ i+budget) (lt : i < n)
    (map : Direct.Mapped r k root) (h : Reached r k root 0x206f00) (area : HighClear (r.state k).cpu.external dst n)
    (base : reg (stage r k) 0 = dst + Direct.directOffset) (idx : reg (stage r k) 1 = num i)
    (count : reg (stage r k) 2 = num n) (zero : (reg (stage r k) 6).setWidth 8 = 0) :
    ∃ l, HighCleared r k l root dst i n := by
  induction budget generalizing i k with
  | zero => omega
  | succ budget ih =>
    have hi := area.hi
    have loc : (dst+num i).toNat = dst.toNat+i := by
      rw [BitVec.toNat_add,wordValue (by omega),Nat.mod_eq_of_lt (by omega)]

    have upper := area.byte lt
    have place : Direct.Place (dst+num i) := .inr ⟨upper.lo,upper.hi⟩
    obtain ⟨cpu,store⟩ := Direct.zeroStore h map upper (by
      unfold Direct.output
      rw [idx]
      change reg (stage r k) 0 + _ = _
      rw [base,BitVec.add_assoc,BitVec.add_comm Direct.directOffset,←BitVec.add_assoc])
    letI := binding r k
    have eff : EffectAt r k root cpu 0x206f04 (dst+num i) ((reg (stage r k) 6).setWidth 8) := store.toWriteEdge
    have step : quietResult r k cpu := eff.processor o.booted
    have a := step.atNext o store.ready store.pc h.covered
    have regs (j : BitVec 5) : reg (stage r (k+1)) j = reg (stage r k) j := by
      rw [step.next o]; exact store.regs j
    have storeFlow : Flow r k (k+1) (HighRange dst i n) :=
      (Direct.storeFlow o h.covered eff place).allow (by rintro x rfl; exact ⟨by omega,by omega⟩)
    have atByte : (r.state (k+1)).cpu.external[dst+num i]? = some 0 := by
      rw [Direct.physicalByte o.booted h.covered eff _ place.protectedByte,zero]
      have eq := memStore_getElem?_self_of_le (r.state k).cpu.external (dst+num i) (0#8)
        (by decide) 0 (by decide)
      rw [show dst+num i+BitVec.ofNat 64 0 = dst+num i by simp] at eq
      exact eq.trans (by decide)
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
    have flow := storeFlow.trans (.plain st)
    have kept (j : BitVec 5) (j1 : j ≠ 1) : reg (stage r (k+4)) j = reg (stage r k) j := by
      rw [d.regs,c.regs,b.other j j1,regs]
    have head : (r.state (k+4)).cpu.external[dst+num i]? = some 0 :=
      (st.high.ram _ (.inr upper.lo)).trans atByte
    by_cases next : i+1 < n
    · rw [decide_eq_true next] at d
      obtain ⟨l,res⟩ := ih (i:=i+1) (by omega) next (flow.mapped map (by
        intro x hit hx
        have hi : x.toNat < 0x21a00000 := hit.2
        have := area.lo; have := hx.1; omega)) d.dest (area.flow flow)
        ((kept 0 (by decide)).trans base) (by rw [d.regs,c.regs,inc])
        ((kept 2 (by decide)).trans count) (by rw [kept 6 (by decide),zero])
      refine ⟨l,res.dest,fun j j1 => (res.keep j j1).trans (kept j j1),
        flow.trans (res.flow.allow fun x hx => ⟨Nat.le_trans (by omega) hx.1,hx.2⟩),?_⟩
      intro j ge top
      by_cases same : i = j
      · subst j
        exact (res.flow.frame _ place.protectedByte (fun bad => by have := bad.1; omega)).trans head
      exact res.zero j (by omega) top
    · rw [decide_eq_false next] at d
      exact ⟨k+4,d.dest,kept,flow,fun j ge top => by rw [show j=i by omega]; exact head⟩

private theorem afterClear (f : Flow r k l (RangeMask dst n))
    (c : Contains (r.state k).cpu.external a v) (bound : a.toNat ≤ sp.toNat)
    (away : SafeClear sp dst n) : Contains (r.state l).cpu.external a v := by
  have := c.hi
  have := c.lo
  refine ⟨f.cell c.toCell,(flowMemLoadEq f a 64 (by omega) ?_).trans c.value⟩
  intro j hj hx
  have := Pipes.small_add (a:=a) (i:=j) (by omega)
  unfold SafeClear at away
  unfold RangeMask at hx
  omega

theorem memset_high_zero (o : Ordinary r) (h : Entering r k root 0x206ef0 ret 1)
    (map : Direct.Mapped r k root) (area : HighClear (r.state k).cpu.external dst n) (pos : 0 < n)
    (di : reg (stage r k) 7 = dst+Direct.directOffset) (zero : (reg (stage r k) 6).setWidth 8 = 0)
    (count : reg (stage r k) 2 = num n) (safe : SafeClear (reg (stage r k) 4) dst n) :
    ∃ t, SyscallResult r k t root ret (reg (stage r k) 4) (dst+Direct.directOffset)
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
  have g := align2 o f.dest (by constructor; decide; decide; kernel_rfl)
  have pre := ((((b.still.trans c.still).trans d.still).trans e.still).trans f.still).trans g.still
  have keep (j : BitVec 5) (j0 : j ≠ 0) (j1 : j ≠ 1) (j5 : j ≠ 5) :
      reg (stage r (k+7)) j = reg (stage r (k+1)) j := by
    rw [g.regs,f.other j j1,e.regs,d.regs,c.other j j0,b.other j j5]
  have ax : reg (stage r (k+7)) 0 = dst+Direct.directOffset := by
    rw [g.regs,f.other 0 (by decide),e.regs,d.regs,c.val,b.other 7 (by decide),a.regs 7 (by decide),di]
  obtain ⟨l,loop⟩ := highClearLoop (i:=0) o n (by omega) pos ((front.trans (.plain pre)).mapped map (by
    intro x hit hx
    have lo : 0x1a00000 ≤ x.toNat := hit.1
    have := h.stack.words.first.hi; have := hx.2; omega)) g.dest
    (area.flow (front.trans (.plain pre))) ax (by rw [g.regs,f.val]; rfl)
    (by rw [keep 2 (by decide) (by decide) (by decide),a.regs 2 (by decide),count])
    (by rw [keep 6 (by decide) (by decide) (by decide),a.regs 6 (by decide),zero])
  have body : Flow r (k+1) l (RangeMask dst n) := (Flow.plain pre).trans loop.flow
  have ws := (h.stack.push a).words
  rw [a.ptr] at ws
  have ptr : reg (stage r l) 4 = reg (stage r k) 4-8 := by
    rw [loop.keep 4 (by decide),keep 4 (by decide) (by decide) (by decide),a.ptr]
  have pop0 := pop o loop.dest ptr (afterClear body ws.first (by have := sub8Bound a.entry; omega) safe)
    0x5d (by unfold PopOpcode; decide) (by decide) (by constructor; decide; decide; kernel_rfl)
  have rr := ws.rest.first
  rw [BitVec.sub_add_cancel] at rr
  have pop1 := leave o pop0.dest (pop0.ptr.trans (BitVec.sub_add_cancel _ _))
    ((afterClear body rr (Nat.le_refl _) safe).move pop0.below) h.low (by constructor; decide; decide; kernel_rfl)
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
    exact (ep.high.ram _ (.inr (area.byte hj).lo)).trans (loop.zero j (Nat.zero_le _) hj)

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l n sz b off : Nat} {root ret sp : Word} {i : Slot}

private theorem gapMaskStep (o : Ordinary r) (h : Reached r k root 0x2034d4) :
    Changed r k root 0x2034da 1 ((lo (stage r k) 1 &&& 4095).setWidth 64) ∧
    cc (stage r (k+1)) 4 = decide (lo (stage r k) 1 &&& 4095 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2034da
    (and_r32_imm32_effect_step 0x2034d4 0xe1 4095 rfl rfl)
    (and_r32_imm32_effect_exact 0x2034d4 0xe1 4095 rfl rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl
  · rw [cc,condHolds_4,(Fetched.result step o).next o]
    exact e.flags.2.2.2.1

private theorem gapCheck (o : Ordinary r) (h : Reached r k root 0x2034d2)
    (ax : reg (stage r k) 0 = num sz) (bd : sz ≤ 8388608) :
    Reached r (k+3) root (if sz%4096 = 0 then 0x20353f else 0x2034dc) ∧
    Still r k (k+3) ∧ reg (stage r (k+3)) 1 = num (sz%4096) ∧
    ∀ j, j ≠ 1 → reg (stage r (k+3)) j = reg (stage r k) j := by
  have a : Changed r k root 0x2034d4 1 ((lo (stage r k) 0).setWidth 64) :=
    mov32RRStep o h 0xc1 rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨b,z⟩ := gapMaskStep o a.dest
  have val : reg (stage r (k+2)) 1 = num (sz%4096) := by
    rw [b.val,lo,a.val,lo_of_setWidth64,lo,ax,pageOffset _ (by omega)]
  have flag : cc (stage r (k+2)) 4 = decide (sz%4096 = 0) := by
    rw [z,decide_eq_decide]
    rw [b.val] at val
    constructor
    · intro eq
      rw [eq] at val
      have v := congrArg BitVec.toNat val
      rw [wordValue (by omega)] at v
      exact v.symm
    · intro eq
      rw [eq] at val
      exact (lo_of_setWidth64 _).symm.trans (congrArg (fun x : Word => x.setWidth 32) val)
  have c := cond8 o b.dest 4 0x63 _ flag (by constructor; decide; decide; kernel_rfl) (by decide)
  refine ⟨?_,(a.still.trans b.still).trans c.still,(c.regs 1).trans val,?_⟩
  · by_cases eq : sz%4096 = 0
    · rw [ite_eq_left (by omega)]; rw [decide_eq_true eq] at c; exact c.dest
    · rw [ite_eq_right eq]; rw [decide_eq_false eq] at c; exact c.dest
  · intro j ne; rw [c.regs,b.other j ne,a.other j ne]

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k : Nat} {root : Word}
private theorem gapAdd (o : Ordinary r) (h : Reached r k root 0x2034fc) :
    Changed r k root 0x203503 2 (reg (stage r k) 2 + num 4096) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x203503
    (add_r64_imm32_effect_step 0x2034fc 0x48 0xc2 4096 (by decide) rfl rfl)
    (add_r64_imm32_effect_exact 0x2034fc 0x48 0xc2 4096 (by decide) rfl rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem gapShift (o : Ordinary r) (h : Reached r k root 0x20350c) :
    Changed r k root 0x203510 6 (reg (stage r k) 6 <<< 12) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x203510
    (shl_r64_imm8_effect_step 0x20350c 0x48 0xe6 12 (by decide) rfl rfl)
    (shl_r64_imm8_effect_exact 0x20350c 0x48 0xe6 12 (by decide) rfl rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

private theorem gapBase (o : Ordinary r) (h : Reached r k root 0x203510)
    (rd : Backed (r.state k).cpu.external 0x20d000 8) :
    Changed r k root 0x203517 6 (reg (stage r k) 6 + pool (r.state k).cpu.external) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x203517
    (add_r64_m64_effect_step_data 0x203510 0x48 (by decide) 6 (.rip 0x9ae9) (by decide) rfl rfl)
    (add_r64_m64_effect_exact_data 0x203510 0x48 (by decide) 6 (.rip 0x9ae9) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ (by constructor; decide; decide; kernel_rfl) rfl rfl
  have val : reg t 6 = reg (stage r k) 6 + memLoad (stage r k).external 0x20d000 64 := e.writes
  rw [Backed.load (n:=64) rd,stage_ram] at val
  exact Fetched.change step o val fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

private theorem gapDirect (o : Ordinary r) (h : Reached r k root 0x20351e) :
    Changed r k root 0x203528 7 Direct.directOffset := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x203528
    (mov_r64_imm64_effect_step 0x20351e 0x48 0xbf (by decide)
      (by unfold MovImmOpcode; decide) 0xffff800000000000)
    (mov_r64_imm64_effect_exact 0x20351e 0x48 0xbf (by decide)
      (by unfold MovImmOpcode; decide) 0xffff800000000000)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l n sz b off : Nat} {root ret sp : Word} {i : Slot}

private theorem gapLookup (o : Ordinary r) (h : Reached r k root 0x2034dc)
    (ax : reg (stage r k) 0 = num sz) (bd : sz < 8388608)
    (bp : reg (stage r k) 5 = sp+40)
    (stride : Contains (r.state k).cpu.external (localAt sp 1) (num (8296*i.val)))
    (live : Resident (r.state k).cpu.external) :
    let b := blockNo (r.state k).cpu.external i (sz/4096)
    Reached r (k+6) root (if b = 0 then 0x20353f else 0x2034f2) ∧
    Still r k (k+6) ∧ reg (stage r (k+6)) 6 = num b ∧
    ∀ j, j ≠ 2 → j ≠ 6 → reg (stage r (k+6)) j = reg (stage r k) j := by
  have a : Changed r k root 0x2034df 2 (reg (stage r k) 0) :=
    mov64RRStep o h 0x48 0xc2 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have c : Changed r (k+1) root 0x2034e3 2 (reg (stage r (k+1)) 2 >>> 12) :=
    (Trap.shr64Imm8Step o a.dest 0x48 0xea 12 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)).1
  have st := a.still.trans c.still
  have local1 := stride.move st.frame
  have d : Changed r (k+2) root 0x2034e7 6 (num (8296*i.val)) := by
    rw [←local1.value]
    exact Trap.load64Step o c.dest 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 6 (by constructor; decide; decide; kernel_rfl)
      (by change reg (stage r (k+2)) 5 + (0xd0#8).signExtend 64 = _
          rw [c.other 5 (by decide),a.other 5 (by decide),bp,localAt,BitVec.add_assoc,BitVec.sub_eq_add_neg]
          exact congrArg (sp + ·) (by decide)) local1.writable.toBacked
  let slot := wrSlot i sz
  have ib := i.isLt
  have loc := inodeAt_val i
  have ha : slot.toNat = (inodeAt i).toNat + (104+4*(sz/4096)) := Pipes.small_add (by omega)
  have pre := st.trans d.still
  have e : Changed r (k+3) root 0x2034ee 6
      (num (ramReadU32 (r.state (k+3)).cpu.external slot).toNat) :=
    Dispatch.load32LowStep o d.dest 6 (.sib 6 (some 2) 2 (.d32 0x222b48)) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
      (by change reg (stage r (k+3)) 6 + (reg (stage r (k+3)) 2 <<< 2) + num 0x222b48 = slot
          rw [d.val,d.other 2 (by decide),c.val,a.val,ax,numShr _ _ (by omega),numShl _ _ (by omega)]
          unfold slot wrSlot inodeAt
          rw [num_add,num_add,num_add]
          exact congrArg num (by omega))
      ((live.flow (P:=StackPart sp) (.plain pre)).backed (by omega) (by omega))
  let v := memLoad (r.state k).cpu.external slot 32
  have val : reg (stage r (k+4)) 6 = v.setWidth 64 := by
    rw [e.val,num_word_eq_memLoad32,stillMemLoadEq pre _ _ (by omega)]
  obtain ⟨f,z⟩ := test32SelfStep o e.dest 0xf6 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have flag : cc (stage r (k+5)) 4 = decide (v.toNat = 0) := by
    change cc _ 4 = decide (lo (stage r (k+4)) 6 = 0) at z
    rw [z,lo,val,lo_of_setWidth64]
    simp
    exact ⟨fun eq => by rw [eq]; rfl,fun eq => BitVec.eq_of_toNat_eq eq⟩
  have g := cond8 o f.dest 4 0x4d _ flag (by constructor; decide; decide; kernel_rfl) (by decide)
  refine ⟨?_,((pre.trans e.still).trans f.still).trans g.still,?_,?_⟩
  · change Reached _ _ _ (if v.toNat = 0 then _ else _)
    split
    · rename_i h0; rw [decide_eq_true h0] at g; exact g.dest
    · rename_i hn; rw [decide_eq_false hn] at g; exact g.dest
  · rw [g.regs,f.regs,val]
    change v.setWidth 64 = num v.toNat
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,num,BitVec.toNat_ofNat]
  · intro j j2 j6; rw [g.regs,f.regs,e.other j j6,d.other j j6,c.other j j2,a.other j j2]

private theorem gapLen (o : Ordinary r) (h : Reached r k root 0x2034f2)
    (ax : reg (stage r k) 0 = num sz) (bx : reg (stage r k) 3 = num off)
    (bd : sz < off) (limit : off < 8388608) :
    Reached r (k+5) root 0x20350a ∧ Still r k (k+5) ∧
    reg (stage r (k+5)) 2 = num (min off ((sz/4096+1)*4096)) ∧
    ∀ j, j ≠ 2 → reg (stage r (k+5)) j = reg (stage r k) j := by
  have a : Changed r k root 0x2034f5 2 (reg (stage r k) 0) :=
    mov64RRStep o h 0x48 0xc2 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have c : Changed r (k+1) root 0x2034fc 2 (reg (stage r (k+1)) 2 &&& 0xfffffffffffff000) :=
    Trap.and64Imm32Step o a.dest 0x48 0xe2 0xfffff000 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have d := gapAdd o c.dest
  have dx : reg (stage r (k+3)) 2 = num ((sz/4096+1)*4096) := by
    rw [d.val,c.val,a.val,ax,Transfer.pageMask,Transfer.pageStart,wordValue (by omega),num_add]
    exact congrArg num (by omega)
  have keep (j : BitVec 5) (ne : j ≠ 2) : reg (stage r (k+3)) j = reg (stage r k) j := by
    rw [d.other j ne,c.other j ne,a.other j ne]
  obtain ⟨e,fl⟩ := cmp64RRStep o d.dest 0x48 0xda (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have flag : cc (stage r (k+4)) 3 = !decide ((sz/4096+1)*4096 < off) := by
    rw [cc,fl,condHolds_3]
    change (!decide ((reg (stage r (k+3)) 2).toNat < (reg (stage r (k+3)) 3).toNat)) = _
    rw [dx,keep 3 (by decide),bx,wordValue (by omega),wordValue (by omega)]
  have f : Changed r (k+4) root 0x20350a 2
      (if cc (stage r (k+4)) 3 then reg (stage r (k+4)) 3 else reg (stage r (k+4)) 2) :=
    cmov64 o e.dest 3 0x48 0xd3 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  refine ⟨f.dest,(((a.still.trans c.still).trans d.still).trans e.still).trans f.still,?_,?_⟩
  · rw [f.val,flag,e.regs,e.regs,dx,keep 3 (by decide),bx]
    by_cases lt : (sz/4096+1)*4096 < off
    · rw [decide_eq_true lt,Nat.min_eq_right (by omega)]; rfl
    · rw [decide_eq_false lt,Nat.min_eq_left (by omega)]; rfl
  · intro j ne; rw [f.other j ne,e.regs,keep j ne]

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l n sz b off hi : Nat} {root ret sp : Word} {i : Slot} {m : Ram}

private theorem gapAddress (o : Ordinary r) (h : Reached r k root 0x20350a)
    (ax : reg (stage r k) 0 = num sz) (cx : reg (stage r k) 1 = num (sz%4096))
    (dx : reg (stage r k) 2 = num hi) (si : reg (stage r k) 6 = num b)
    (bd : sz < hi) (limit : hi < 8388608)
    (boot : Backed (r.state k).cpu.external 0x20d000 8)
    (pl : pool (r.state k).cpu.external = pool m)
    (nz : b ≠ 0) (small : b < 2^32) (high : 2^32 ≤ (blockAddr m b 0).toNat) :
    Reached r (k+12) root 0x20353a ∧ Still r k (k+12) ∧
    reg (stage r (k+12)) 7 = blockAddr m b (sz%4096) + Direct.directOffset ∧
    reg (stage r (k+12)) 6 = 0 ∧ reg (stage r (k+12)) 2 = num (hi-sz) ∧
    ∀ j, j ∈ wrRegs → reg (stage r (k+12)) j = reg (stage r k) j := by
  obtain ⟨c,_⟩ := dec32Step o h 0xce rfl rfl (by constructor; decide; decide; kernel_rfl)
  have e := gapShift o c.dest
  have st := c.still.trans e.still
  have f := gapBase o e.dest (by
    refine ⟨boot.lo,boot.hi,?_⟩
    intro j hj
    rw [st.frame _ (by rw [Pipes.small_add (by change 0x20d000+j < 0x1600000; omega)]; change 0x20d000+j < 0x1600000; omega)]
    exact boot.live j hj)
  let pa := blockAddr m b 0
  have addr : reg (stage r (k+3)) 6 = pa := by
    have v : reg (stage r (k+1)) 6 = ((lo (stage r k) 6 - 1).setWidth 64) := c.val
    have eq : pool (r.state (k+2)).cpu.external = pool m :=
      (stillMemLoadEq st 0x20d000 64 (by decide)).trans pl
    rw [f.val,e.val,v,lo,si,decBlock b nz small,numShl _ _ (by omega),eq,BitVec.add_comm]
    unfold pa blockAddr
    rw [show 2^12 = (4096:Nat) by decide,Nat.add_zero]
  have g : Changed r (k+3) root 0x20351a 8 (reg (stage r (k+3)) 6) :=
    mov64RRStep o f.dest 0x49 0xf0 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have u : Changed r (k+4) root 0x20351e 8 (reg (stage r (k+4)) 8 >>> 32) :=
    (Trap.shr64Imm8Step o g.dest 0x49 0xe8 32 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)).1
  have v := gapDirect o u.dest
  have w : Changed r (k+6) root 0x20352b 7 (reg (stage r (k+6)) 7 + reg (stage r (k+6)) 6) :=
    add64 o v.dest 0x48 0xf7 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨x,z,_⟩ := test64SelfStep o w.dest 0x4d 0xc0 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have flag : cc (stage r (k+8)) 4 = false := by
    change cc _ 4 = decide (reg (stage r (k+7)) 8 = 0) at z
    rw [z,w.other 8 (by decide),v.other 8 (by decide),u.val,g.val,addr]
    exact decide_eq_false (addrShift _ _ high)
  have y : Changed r (k+8) root 0x203532 7
      (if cc (stage r (k+8)) 4 then reg (stage r (k+8)) 6 else reg (stage r (k+8)) 7) :=
    cmov64 o x.dest 4 0x48 0xfe (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have q : Changed r (k+9) root 0x203535 7 (reg (stage r (k+9)) 7 + reg (stage r (k+9)) 1) :=
    add64 o y.dest 0x48 0xcf (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨s,_⟩ := sub64RR o q.dest 0x48 0xc2 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have t : Changed r (k+11) root 0x20353a 6 0 := xor32SelfStep o s.dest 0xf6 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have keep (j : BitVec 5) (j6 : j ≠ 6) (j7 : j ≠ 7) (j8 : j ≠ 8) :
      reg (stage r (k+9)) j = reg (stage r k) j := by
    rw [y.other j j7,x.regs,w.other j j7,v.other j j7,u.other j j8,g.other j j8,
      f.other j j6,e.other j j6,c.other j j6]
  refine ⟨t.dest,(((((((((st.trans f.still).trans g.still).trans u.still).trans v.still).trans
    w.still).trans x.still).trans y.still).trans q.still).trans s.still).trans t.still,?_,t.val,?_,?_⟩
  · rw [t.other 7 (by decide),s.other 7 (by decide),q.val,keep 1 (by decide) (by decide) (by decide),
      cx,y.val,flag,ite_eq_right (by decide),x.regs,w.val,v.val,v.other 6 (by decide),
      u.other 6 (by decide),g.other 6 (by decide),addr,BitVec.add_assoc,BitVec.add_comm Direct.directOffset]
    rw [blockPlus,Nat.zero_add]
  · have sub : reg (stage r (k+11)) 2 = reg (stage r (k+10)) 2 - reg (stage r (k+10)) 0 := s.val
    rw [t.other 2 (by decide),sub,q.other 2 (by decide),q.other 0 (by decide),
      keep 2 (by decide) (by decide) (by decide),keep 0 (by decide) (by decide) (by decide),
      dx,ax,numSub (by omega) (by omega)]
  · intro j hj
    have ne : j ≠ 2 ∧ j ≠ 6 ∧ j ≠ 7 ∧ j ≠ 8 :=
      (by decide +kernel : ∀ j, j ∈ wrRegs → j ≠ 2 ∧ j ≠ 6 ∧ j ≠ 7 ∧ j ≠ 8) j hj
    rw [t.other j ne.2.1,s.other j ne.1,q.other j ne.2.2.1,keep j ne.2.1 ne.2.2.1 ne.2.2.2]

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l n sz b off hi : Nat} {root ret sp dst : Word} {i : Slot} {m : Ram}

private theorem gapCall (o : Ordinary r) (h : Reached r k root 0x20353a)
    (ptr : reg (stage r k) 4 = sp) (room : Space (r.state k).cpu.external sp 2)
    (map : Direct.Mapped r k root) (area : HighClear (r.state k).cpu.external dst n) (pos : 0 < n)
    (di : reg (stage r k) 7 = dst+Direct.directOffset)
    (si : reg (stage r k) 6 = 0) (dx : reg (stage r k) 2 = num n) :
    ∃ t, Reached r t root 0x20353f ∧
      Flow r k t (fun x => StackPart sp x ∨ RangeMask dst n x) ∧
      (∀ j, j ∈ wrRegs → reg (stage r t) j = reg (stage r k) j) ∧
      ∀ j < n, (r.state t).cpu.external[dst+num j]? = some 0 := by
  have pushed : Pushed r k root 0x206ef0 (sp-8) 0x20353f :=
    call o h (by rw [ptr]) room.fst 0x39b1 (by constructor; decide; decide; kernel_rfl) (by decide)
  have bd := sub8Bound room.fst
  have top := room.fst.hi
  have topSp : sp.toNat ≤ 0x1600000 := by
    have e : (sp-8+8).toNat = (sp-8).toNat+8 := by
      rw [BitVec.toNat_add,show (8:Word).toNat=8 from rfl,Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.sub_add_cancel] at e; omega
  have front := Flow.push pushed bd
  have ent : Entering r (k+1) root 0x206ef0 0x20353f 1 :=
    ⟨pushed.dest,.start (by rw [pushed.ptr]; exact room.rest.move (fun _ x => pushed.keep x))
      (by rw [pushed.ptr]; exact ⟨pushed.keep pushed.entry,pushed.top⟩),by decide⟩
  have mp := front.mapped map (by
    intro x hit hx
    have lo : 0x1a00000 ≤ x.toNat := hit.1
    have := hx.2; omega)
  obtain ⟨l,done,bytes⟩ := memset_high_zero o ent mp (area.flow front) pos
    (by rw [pushed.regs 7 (by decide),di])
    (by rw [pushed.regs 6 (by decide),si]; rfl)
    (by rw [pushed.regs 2 (by decide),dx])
    (.inr (by rw [pushed.ptr]; have := area.lo; omega))
  refine ⟨l,done.dest,(front.allow fun _ hx => .inl hx).trans (done.flow.allow ?_),?_,bytes⟩
  · intro x hx
    rw [pushed.ptr] at hx
    exact hx.imp_left fun h => ⟨h.1,by have := h.2; omega⟩
  · intro j hj
    by_cases j4 : j = 4
    · rw [j4,done.rsp,pushed.ptr,BitVec.sub_add_cancel,ptr]
    have cj : callee j := by
      simp only [wrRegs,List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [callee_saved_mem] <;> decide
    rw [done.callee j cj j4,pushed.regs j j4]

private theorem HighClear.range (a : HighClear m dst n) (x : Word) :
    RangeMask dst n x ↔ ∃ j < n, x = dst+num j := by
  have := a.hi
  unfold RangeMask
  constructor
  · intro h
    refine ⟨x.toNat-dst.toNat,by omega,?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,wordValue (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · rintro ⟨j,lt,rfl⟩
    rw [BitVec.toNat_add,wordValue (by omega),Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega,by omega⟩

private theorem ReadPool.area (a : ReadPool m) (nz : b ≠ 0) (ok : b ≤ capacity m)
    (pos : 0 < n) (fit : sz%4096+n ≤ 4096) :
    HighClear m (blockAddr m b (sz%4096)) n := by
  have lo := a.pages b nz ok (sz%4096) (by omega)
  refine ⟨lo.1,?_,?_⟩
  · have last := (a.pages b nz ok (sz%4096+(n-1)) (by omega)).2.1
    rw [←blockPlus,BitVec.toNat_add,wordValue (by omega),Nat.mod_eq_of_lt (by have := lo.2.1; omega)] at last
    omega
  · intro j hj; rw [blockPlus]; exact (a.pages _ nz ok _ (by omega)).2.2

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t n sz b off hi : Nat} {root ret sp dst entry : Word} {i : Slot} {m : Ram}

def GapSetup (r : KernelRun) (k l : Nat) (root ret : Word) (off n : Nat) (i : Slot) :=
  WriteSetup r k l root ret (num off) (num n) i 0x20353f
    (fun x => StackPart (reg (stage r (k+7)) 4) x ∨ gapBytes (r.state k).cpu.external i off x) ∧
  gapZeros (r.state k).cpu.external (r.state l).cpu.external i off

private theorem WriteSetup.next (s : WriteSetup r k l root ret (num off) (num n) i entry)
    (dest : Reached r t root 0x20353f)
    (fl : Flow r l t (fun x => StackPart (reg (stage r (k+7)) 4-72) x ∨
      gapBytes (r.state k).cpu.external i off x))
    (keep : ∀ j, j ∈ wrRegs → reg (stage r t) j = reg (stage r l) j)
    (zero : gapZeros (r.state k).cpu.external (r.state t).cpu.external i off) :
    GapSetup r k t root ret off n i := by
  let sp := reg (stage r (k+7)) 4
  have room := flowSpace s.flow s.start.saved.stack.free
  have v : (sp-72).toNat+72 = sp.toNat := localLoc (d:=9) room (by decide) (by decide)
  have v1 := localLoc (d:=1) room (by decide) (by decide)
  have v7 := localLoc (d:=7) room (by decide) (by decide)
  have back : Pipes.Above (r.state t).cpu.external (r.state l).cpu.external (sp-72) := by
    intro x lo hi
    apply fl.frame _ (.inl hi)
    rintro (low|high)
    · have := low.2; change x.toNat < (sp-72).toNat at this; omega
    · have := high.1; omega
  refine ⟨⟨s.start,dest,(s.flow.allow fun _ h => .inl h).trans (fl.allow ?_),
    (keep 4 (by decide)).trans s.ptr,(keep 5 (by decide)).trans s.bp,
    (keep 3 (by decide)).trans s.offset,(keep 14 (by decide)).trans s.count,
    s.stride.above (by unfold sp at v ⊢; omega) back,s.src.above (by unfold sp at v ⊢; omega) back⟩,zero⟩
  intro x hx
  exact hx.imp_left fun h => ⟨h.1,by have := h.2; unfold sp at v; omega⟩

private theorem WriteSetup.allFlow (s : WriteSetup r k l root ret (num off) (num n) i entry) :
    Flow r k l (StackPart (reg (stage r k) 4)) :=
  s.start.saved.flow.trans (s.flow.allow fun _ h => ⟨h.1,Nat.lt_of_lt_of_le h.2 s.start.saved.bound⟩)

private theorem writeGapBody (o : Ordinary r)
    (s : WriteSetup r k l root ret (num off) (num n) i 0x2034d2)
    (ax : reg (stage r l) 0 = num (fileSize (r.state k).cpu.external i))
    (live : Resident (r.state k).cpu.external)
    (inv : RamfsInvariants (r.state k).cpu.external) (pages : ReadPool (r.state k).cpu.external)
    (map : Direct.Mapped r k root) (room : Space (r.state k).cpu.external (reg (stage r (k+7)) 4-72) 2)
    (top : (reg (stage r k) 4).toNat ≤ 0x1600000)
    (gt : fileSize (r.state k).cpu.external i < off) (lt : off < 8388608) :
    ∃ t, GapSetup r k t root ret off n i := by
  let m := (r.state k).cpu.external
  let sp := reg (stage r (k+7)) 4
  let sz := fileSize m i
  let b := blockNo m i (sz/4096)
  have bound : sz < off := gt
  obtain ⟨pc,st,cx,keep⟩ := gapCheck o s.pc ax (by omega)
  by_cases aligned : sz%4096 = 0
  · rw [ite_eq_left aligned] at pc
    refine ⟨l+3,s.next pc (.plain st) (fun j hj => keep j ?_) ?_⟩
    · exact (by decide +kernel : ∀ j, j ∈ wrRegs → j ≠ 1) j hj
    · intro x hx; exact False.elim (hx.2.2.1 aligned)
  rw [ite_eq_right aligned] at pc
  have head := s.allFlow.trans (.plain st)
  obtain ⟨pc2,st2,si,keep2⟩ := gapLookup o pc ((keep 0 (by decide)).trans ax)
    (by omega) ((keep 5 (by decide)).trans s.bp) (s.stride.move st.frame) (live.flow head)
  have ib := i.isLt
  have loc := inodeAt_val i
  have ha : (wrSlot i sz).toNat = (inodeAt i).toNat + (104+4*(sz/4096)) := Pipes.small_add (by omega)
  have block : blockNo (r.state (l+3)).cpu.external i (sz/4096) = b :=
    congrArg BitVec.toNat (stackLoad head (wrSlot i sz) 32 (by omega))
  rw [block] at pc2 si
  have both := st.trans st2
  have saved (j : BitVec 5) (hj : j ∈ 0 :: wrRegs) :
      reg (stage r (l+9)) j = reg (stage r l) j := by
    have ne : j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 6 :=
      (by decide +kernel : ∀ j, j ∈ 0 :: wrRegs → j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 6) j hj
    rw [keep2 j ne.2.1 ne.2.2,keep j ne.1]
  by_cases sparse : b = 0
  · rw [ite_eq_left sparse] at pc2
    refine ⟨l+9,s.next pc2 (.plain both) (fun j hj => saved j (List.mem_cons_of_mem _ hj)) ?_⟩
    intro x hx; exact False.elim (hx.2.2.2.1 sparse)
  rw [ite_eq_right sparse] at pc2
  have own : owns m i (sz/4096) b := ⟨by omega,sparse,rfl⟩
  have ok := (inv.valid own).2.2.2
  have high := (pages.pages b sparse ok 0 (by decide)).1
  obtain ⟨pc3,st3,dx,keep3⟩ := gapLen o pc2 ((saved 0 (by decide)).trans ax)
    ((saved 3 (by decide)).trans s.offset) gt lt
  let hi := min off ((sz/4096+1)*4096)
  have ends : sz < hi ∧ hi ≤ off ∧ sz%4096+(hi-sz) ≤ 4096 := by unfold hi; omega
  have pre := s.allFlow.trans (.plain (both.trans st3))
  have boot : Backed (r.state (l+14)).cpu.external 0x20d000 8 := by
    have a := pages.boot
    refine ⟨a.lo,a.hi,fun j hj => pre.live _ (.inl ?_) (a.live j hj)⟩
    rw [Pipes.small_add (by change 0x20d000+j < 0x1600000; omega)]
    change 0x20d000+j < 0x1600000; omega
  have ax3 : reg (stage r (l+14)) 0 = num sz := by rw [keep3 0 (by decide),saved 0 (by decide),ax]
  have cx3 : reg (stage r (l+14)) 1 = num (sz%4096) := by
    rw [keep3 1 (by decide),keep2 1 (by decide) (by decide),cx]
  have si3 : reg (stage r (l+14)) 6 = num b := by rw [keep3 6 (by decide),si]
  obtain ⟨pc4,st4,di4,si4,dx4,keep4⟩ := gapAddress o pc3 ax3 cx3 dx si3 ends.1
    (Nat.lt_of_le_of_lt ends.2.1 lt) boot (m:=m) (stackLoad pre _ _ (by decide))
    sparse (by unfold capacity wordCount at ok; omega) high
  have stAll := (both.trans st3).trans st4
  have full := s.allFlow.trans (.plain stAll)
  have keepAll (j : BitVec 5) (hj : j ∈ wrRegs) :
      reg (stage r (l+26)) j = reg (stage r l) j := by
    have ne := (by decide +kernel : ∀ j, j ∈ wrRegs → j ≠ 2) j hj
    rw [keep4 j hj,keep3 j ne,saved j (List.mem_cons_of_mem _ hj)]
  have area := pages.area (sz:=sz) (n:=hi-sz) sparse ok (by omega) ends.2.2
  have map := full.mapped map (by
    intro x tab bad
    have lo : 0x1a00000 ≤ x.toNat := tab.1
    have := top; have := bad.2; omega)
  obtain ⟨t,dest,fl,last,bytes⟩ := gapCall o pc4 ((keepAll 4 (by decide)).trans s.ptr)
    (flowSpace full room) map (area.flow full) (by omega) di4 si4 dx4
  refine ⟨t,s.next dest ((Flow.plain stAll).trans (fl.allow ?_))
    (fun j hj => (last j hj).trans (keepAll j hj)) ?_⟩
  · intro x hx
    refine hx.imp_right ?_
    intro hit
    obtain ⟨j,hj,rfl⟩ := (area.range _).mp hit
    exact ⟨(area.byte hj).lo,gt,aligned,sparse,j,hj,blockPlus _ _ _ _⟩
  · rintro x ⟨_,_,_,_,j,hj,rfl⟩
    have headByte := bytes j hj
    rw [blockPlus] at headByte
    exact headByte

theorem ramfs_write_gap (o : Ordinary r) (s : WriteLoopStart r k root ret (num off) (num n))
    (live : Resident (r.state k).cpu.external) (arg : lo (stage r k) 7 = BitVec.ofNat 32 i.val)
    (inv : RamfsInvariants (r.state k).cpu.external) (pages : ReadPool (r.state k).cpu.external)
    (map : Direct.Mapped r k root) (room : Space (r.state k).cpu.external (reg (stage r (k+7)) 4-72) 2)
    (top : (reg (stage r k) 4).toNat ≤ 0x1600000) (lt : off < 8388608) :
    ∃ t, GapSetup r k t root ret off n i := by
  obtain ⟨setup,ax⟩ := ramfs_write_size o s live arg
  rw [wordValue (by omega)] at setup
  by_cases gap : fileSize (r.state k).cpu.external i < off
  · rw [ite_eq_left gap] at setup
    exact writeGapBody o setup (by simpa [num,fileSize] using ax) live inv pages map room top gap lt
  rw [ite_eq_right gap] at setup
  refine ⟨k+26,setup.next setup.pc .refl (fun _ _ => rfl) ?_⟩
  intro x hx; exact False.elim (gap hx.2.1)

end Ramfs

namespace Direct
open X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
variable {r : KernelRun} {k : Nat} {s : Cpu} {root pa : Word}

section
variable [b : Bindings]

private theorem translateWord (r : Active root s) (h : Enabled root s)
    (l : Address_Translation) (access : Memory_Access_Type) (count : Nat)
    (hnum : l.num_bytes = count) (pos : 0 < count)
    (fit : l.linear_address.toNat%4096 + count ≤ 4096)
    (shadow : l.is_shadow_stack_access = false) (cpl : l.translation_cpl = 0)
    {pa : Address} (lo : 2^32 ≤ pa.toNat) (hi : pa.toNat + count ≤ 2^38)
    (addr : l.linear_address = pa + directOffset) :
    ∃ p, (Translate_Linear_To_Physical l access).run s = (.ok p, s) ∧
      IdentityAccess p pa count := by
  obtain ⟨tr,ht,res,_,wb⟩ := translate r h l access shadow cpl lo (by omega) addr
  refine ⟨_,bus_translateLinearToPhysical_run s s l access tr r.cr0
    (isLinearAccessSplitAcross4KBPages_run_of_fits s _ _ r.cr0 (by omega) (by omega)) ht,
    ⟨by show 0 ≤ l.translation_cpl ∧ l.translation_cpl ≤ 3; omega, fun hs => ?_, fun i => ?_,wb⟩⟩
  · cases hs
  · simp only [physicalByteAddress,singleTranslation,Bool.false_and,Bool.false_eq_true,
      ↓reduceIte,res]
    rfl

private theorem logicalWord (r : Active root s) (h : Enabled root s) (seg : Segment) (off va : Address)
    (access : SegAccess seg off va) {n : Nat}
    (hn : n = 64) (fit : va.toNat%4096 + 8 ≤ 4096)
    {pa : Address} (ok : Span s.external va pa (n/8)) (v : BitVec n) :
    (Logical_Mem_Write (size := n) seg off v .Normal_Alignment false false .Memory_Type_Unknown false).run s =
      (.ok (), {dataAccess s "store" with external := memStore s.external pa v}) := by
  let t : Cpu := {s with oracle := oracleSkip s.oracle 464}
  have rt : Active root t := r.of_fixedPart rfl r.tables
  have ht : Enabled root t := h.keep rfl (fun _ _ => rfl)
  have hl := linear r seg off va access n (by omega) ok
  obtain ⟨p,tr,id⟩ := translateWord rt ht (accessLinear s seg off va n)
    .Memory_Write (n/8) rfl (by omega) (by change va.toNat%4096+n/8 ≤ 4096; omega) rfl r.kernel ok.lo ok.hi ok.address
  letI := fetch root
  letI := data root
  have phys := physicalMemWrite_run n (by omega) id v t rt.smrr ok.present
  unfold Logical_Mem_Write
  rw [X86Proofs.accelerated_eq_self]
  unfold Logical_Mem_Write.source
  subst n <;>
  · simp (config := { decide := true }) only [assert_of_true, ↓reduceIte, pure_bind]
    rw [specM_bind_run _ _ (checkWritePermission_run_of_mode _ _
      (in64BitMode_of_flatCode64 r.cpu.cs r.cpu.efer.lma))]
    refine (specM_bind_run _ _ (createLogicalAddress_run s seg off _ (by decide))).trans ?_
    refine (specM_bind_run _ _ (show (get : X86.Runtime.SpecM X86.Exception Cpu Cpu).run t = (.ok t,t) from rfl)).trans ?_
    refine (specM_bind_run _ _ hl).trans ?_
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (checkDataWriteBreakpoint_run t _ _ rt.cpu.debug)).trans ?_
    refine (specM_bind_run _ _ tr).trans ?_
    exact phys

end

private theorem highImmForm [Bindings] {pa : Address} (s t u : Cpu)
    (ip : BitVec 64)
    (ctx : Instruction_Context)
    (mod : BitVec 2) (rm : BitVec 3)
    (hsize : ctx.operand_size = 64) (haddr : ctx.address_size = 64)
    (hlock : ctx.lock_prefix_present = false) (off next addr : BitVec 64) (seg : Segment)
    (isRip : Bool) {baseUsesRsp : Bool} (imm : BitVec 32)
    (hea : (Effective_Address 64 ctx mod rm 1 ip).run s = (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hfetch : (Mem_Fetch next 32).run t = (.ok imm, u))
    (hrip : Handle_RIP_Relative_Address 64 isRip off (BitVec.add next 4#64) = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin)
    (hu : Active root u) (enable : Enabled root u) (fit : lin.toNat%4096 + 8 ≤ 4096)
    (hw : Span u.external lin pa 8) :
    (X86.Instructions.MOV_MEMv_IMMz_1 ip ctx mod rm).run s =
      (.ok (), writeResult (dataAccess u "store") (.mem pa : Operand 64)
        (movSpec (imm.signExtend 64)) (BitVec.add next 4#64)) := by
  · have hcontext :
        {ctx with operand_size := 64, address_size := 64, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    have hu' : Active root (withNextIP u (BitVec.add next 4#64)) := hu.of_fixedPart rfl hu.tables
    have hwrite := logicalWord hu' (enable.keep rfl fun _ _ => rfl) seg addr lin
      hseg (n:=64) rfl fit hw (imm.signExtend 64)
    unfold X86.Instructions.MOV_MEMv_IMMz_1
    have hrip' : ∀ X, X = BitVec.add next 4#64 →
        Handle_RIP_Relative_Address 64 isRip off X = .ok addr := fun X hX => hX ▸ hrip
    refine (specM_bind_run _ _ hea).trans ?_
    repeat spec_bind_rfl
    spec_bind_with hfetch
    iterate 3 spec_bind_rfl
    refine (specM_bind_run _ _ (s := u) (value := addr) (by rw [hrip' _ ?_]; rfl; rfl)).trans ?_
    spec_run [Logical_Mem_Write => hwrite]

private theorem highImmStep [Bindings] {pa : Address} (s : Cpu)
    (r : Active root s) (f : Enabled root s) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32)
    (hcode : codeBytes root s (rex :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm)))
    (hlow : s.RIP.toNat + (7 + am.tail.length) ≤ 2^32)
    (fit : (am.addrAt s (7 + am.tail.length)).toNat%4096 + 8 ≤ 4096)
    (hw : Span s.external (am.addrAt s (7 + am.tail.length)) pa 8) :
    X86.Machine.step s = some (.next (X86Proofs.afterStep s (7 + am.tail.length) fun t =>
      writeResult (dataAccess t "store") (.mem pa : Operand 64)
        (movSpec (imm.signExtend 64)) (BitVec.add s.RIP (BitVec.ofNat 64 (7 + am.tail.length))))) := by
  letI := fetch root
  letI : MemoryLayout Uart.Bus := layout
  have h : ReadyToStep s := r.toReady
  have hlow : s.RIP.toNat + (7+am.tail.length) ≤ memoryLimit Uart.Bus := hlow
  have htl := am.tail_length_le
  have hlow' : s.RIP.toNat + (rex :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm)).length ≤
      memoryLimit Uart.Bus := by
    simp only [List.length_cons, List.length_append, immBytes_length]; omega
  have hdecode := decodeLegacy0_run_of_pfx_C7_memory s h rex (am.modrm 0) (rexContext s.DS rex.toBitVec) rfl
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) (by rw [AddrMode.modrmReg_modrm]) _ hcode hlow'
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP
      (rex :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm)) := hcode
  have hea := effectiveAddress_run_data (beforeFetch s) 4 h.fetchReady am hv
    (rexContext s.DS rex.toBitVec) (AddrContext.rex _ _ am hx hb) hc hlow' 3
    (fun j hj => getElem?_cons3_append _ _ _ _ _ j hj) (by simp; omega) (by omega)
  replace hea : (Effective_Address 64 (rexContext s.DS rex.toBitVec) am.mod am.rm 1
      (BitVec.add s.RIP 3#64)).run (afterFetches (beforeFetch s) 4) =
      (.ok (am.offset (beforeFetch s), nullDataSegment (if am.isStack = true then s.SS else s.DS),
        BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length)), am.isRip, am.baseUsesRsp),
        afterFetches (beforeFetch s) (4 + am.tail.length)) := hea
  have himm := memFetch_run_of_bytesAt_imm (beforeFetch s) (4 + am.tail.length) h.fetchReady hc hlow' 32
    (by decide) imm (3 + am.tail.length)
    (fun j hj => by
      have := immBytes_getElem?_append (rex :: 0xC7 :: am.modrm 0 :: am.tail) imm j hj
      simp only [List.length_cons, List.cons_append] at this
      rwa [show am.tail.length + 1 + 1 + 1 + j = 3 + am.tail.length + j by omega] at this)
    (by simp; omega) (by omega)
  rw [show 4 + am.tail.length + 32 / 8 = 7 + am.tail.length + 1 by omega] at himm
  let u := afterFetches (beforeFetch s) (7 + am.tail.length + 1)
  have hu : Active root u := r.of_fixedPart rfl r.tables
  have enable : Enabled root u := f.keep rfl fun _ _ => rfl
  have hsegs : let seg := if am.isStack then s.SS else s.DS
               seg.is_code.isSome ∧ seg.is_64bit_mode_data_segment.isSome := by
    dsimp only
    split
    · exact ⟨r.ssCode,r.ssData⟩
    · exact ⟨r.dsCode,r.dsData⟩
  have hmode : In64BitMode u := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hend : BitVec.add (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length))) 4#64 =
      BitVec.add s.RIP (BitVec.ofNat 64 (7 + am.tail.length)) := by
    have := add_ofNat_add s.RIP (3 + am.tail.length) 4
    rw [show 3 + am.tail.length + 4 = 7 + am.tail.length by omega] at this
    exact this
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length))) 4#64)
  rw [show am.addr (beforeFetch s) _ = am.addrAt s (7 + am.tail.length) by
    rw [hend]; exact AddrMode.addr_of_gpr rfl _] at hrip
  rw [highImmForm _ _ u _ _ _ _ (hrex.operand_size s.DS) rfl rfl _ _ _ _ _ imm
    hea himm hrip _ (SegAccess.nullData _ hsegs.1 hsegs.2 _) hu enable fit hw, hend] at hdecode
  apply eq_of_finishDecoded (fun t : Cpu => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_rex_legacy0 s _ h rex 0xC7 _ hrex.rexPrefix
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow' hdecode (hmode.of_cs_lma_eq rfl rfl)

end Direct

namespace Direct
open X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
variable {r : KernelRun} {k : Nat} {s t : Cpu} {root pa x p : Word} {m : Uart.Bus} {mem : Ram}

private structure WordSpace (mem : Ram) (pa : Word) : Prop where
  lo : 2^32 ≤ pa.toNat
  hi : pa.toNat+8 ≤ 2^38
  fit : pa.toNat%4096 + 8 ≤ 4096
  live : ∀ i < 8, (mem[pa+num i]?).isSome

private theorem WordSpace.loc (a : WordSpace mem pa) {i : Nat} (h : i < 8) :
    (pa+num i).toNat = pa.toNat+i := by
  have := a.hi
  rw [BitVec.toNat_add,num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

private theorem WordSpace.high (a : WordSpace mem pa) {i : Nat} (h : i < 8) :
    2^32 ≤ (pa+num i).toNat := by rw [a.loc h]; exact Nat.le_trans a.lo (by omega)

private theorem WordSpace.safe (a : WordSpace mem pa) : Safe pa 8 := by
  intro i hi hit
  have top : (pa + BitVec.ofNat 64 i).toNat < 0x21a00000 := hit.2
  exact Nat.not_lt_of_ge (Nat.le_trans (by decide) (a.high hi)) top

private theorem WordSpace.silent (a : WordSpace m.ram pa) (v : Word) :
    (memStore m pa v).writesRev = m.writesRev := by
  have upper (bus : Uart.Bus) (i : Nat) (h : i < 8) :
      (PhysicalMemory.write bus (pa+num i) (storedByte v i)).writesRev = bus.writesRev := by
    have lt : ¬ (pa+num i).toNat < Uart.page.base.toNat + Uart.page.size :=
      Nat.not_lt_of_ge (Nat.le_trans (by decide) (a.high h))
    simp only [PhysicalMemory.write,decide_eq_false lt,Bool.and_false,Bool.false_eq_true,ite_false]
  unfold memStore
  have all : ∀ i ∈ List.range (64/8), i < 8 := fun _ hi => List.mem_range.mp hi
  have h (xs : List Nat) (valid : ∀ i ∈ xs, i < 8) (bus : Uart.Bus) :
      (xs.foldl (fun b i => PhysicalMemory.write b (pa + num i) (storedByte v i)) bus).writesRev = bus.writesRev := by
    induction xs generalizing bus with
    | nil => rfl
    | cons i xs ih =>
      rw [List.foldl_cons,ih (fun j mem => valid j (List.mem_cons_of_mem i mem)),upper _ i (valid i List.mem_cons_self)]
  exact h _ all m

private theorem pageWordStore (h : Reached r k root 0x206f70) (map : Mapped r k root)
    (ok : WordSpace (r.state k).cpu.external pa)
    (addr : reg (stage r k) 0 + (reg (stage r k) 1 <<< 3) = pa+directOffset) :
    ∃ t, @Store (binding r k) root (stage r k) t 0x206f78 pa 64 0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  rw [←stage_ram] at ok
  let s := stage r k
  let am := AddrMode.sib 0 (some 1) 3 .none
  have eq : am.addrAt s (7+am.tail.length) = pa+directOffset := by
    change reg (stage r k) 0 + (reg (stage r k) 1 <<< 3) + 0 = _
    rw [addr]; exact BitVec.add_zero _
  have fit : (am.addrAt s (7+am.tail.length)).toNat%4096+8 ≤ 4096 := by
    have := ok.hi
    have := ok.fit
    rw [eq,BitVec.toNat_add,show directOffset.toNat = 0xffff800000000000 by rfl]
    omega
  have span : Span s.external (am.addrAt s (7+am.tail.length)) pa 8 := by
    refine ⟨eq,ok.lo,ok.hi,?_⟩
    intro i lt
    rw [present]
    exact ok.live i lt
  have link : Slice 0x206f70 (0x48 :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 0)) := (by constructor; decide; decide; kernel_rfl)
  have seen := (link.fetch (s := stage r k) h.code).bytesAt
  rw [←h.pc] at seen
  have step := highImmStep s h.ready map 0x48 (by decide) am (by decide) rfl rfl 0 seen
    (by unfold s; rw [h.pc]; decide) fit span
  let next := BitVec.add s.RIP 8#64
  let t := X86Proofs.afterStep s 8 fun t =>
    {withNextIP (dataAccess t "store") next with external := memStore t.external pa (0#64)}
  have fix : fixedPart t = fixedPart s := fixedPart_afterStep_store s 8 pa (0#64) next
  refine ⟨t,⟨⟨step,h.ready.afterStore (0#64) ok.safe fix rfl,
    (afterStep_store_rip h.ready.toReady 8 pa (0#64) next).trans
      (by unfold next s; rw [h.pc]; rfl),rfl,store_ram _ _ _,ok.silent _,fix⟩,?_⟩⟩
  intro j
  exact (AgreesExcept.afterStep_store s 8 pa (0#64) next).agree (.reg j) (by simp) rfl

private theorem wordQuiet (kernel : Kernel) (eff : EffectAt r k root t p pa (0#64))
    (a : WordSpace (r.state k).cpu.external pa) : NoIssue r k := by
  constructor
  intro σ m action sync env empty count
  apply Device.quiet sync env _ empty (count.trans (eff.cpu kernel).2.symm)
  obtain ⟨bus,link,cfg⟩ := actual kernel r k
  have same : m.bus.cfg = Boot.card r.world.deviceMac :=
    (congrArg NicState.cfg (sync.device.nic.symm.trans link.nic)).trans cfg
  intro mem found x hit
  rw [(eff.cpu kernel).1] at found
  cases found
  rw [same] at hit
  refine (memStore_getElem?_of_ne _ _ _ _ ?_).symm
  intro i hi eq
  exact remoteByte.excluded (.inr (a.high hi)) (eq.symm ▸ hit)

private theorem wordByte (kernel : Kernel) (cov : r.Covered k) (h : EffectAt r k root t p pa (0#64))
    (x : Word) (hx : Protected x) :
    (r.state (k+1)).cpu.external[x]? = (memStore (r.state k).cpu.external pa (0#64))[x]? := by
  letI := binding r k
  rw [Device.outside kernel cov (congrArg Prod.fst (h.processor kernel)) hx.excluded]
  change t.external.ram[x]? = _
  rw [h.ram,stage_ram]

private theorem wordFlow (o : Ordinary r) (cov : r.Covered k) (eff : EffectAt r k root t p pa (0#64))
    (a : WordSpace (r.state k).cpu.external pa) :
    Flow r k (k+1) (RangeMask pa 8) := by
  letI := binding r k
  have ok : quietResult r k t := eff.processor o.booted
  have keep : ∀ x, Protected x → ¬ RangeMask pa 8 x →
      (r.state (k+1)).cpu.external[x]? = (r.state k).cpu.external[x]? := by
    intro x hx ne
    rw [wordByte o.booted cov eff x hx]
    refine memStore_getElem?_of_ne _ _ _ _ ?_
    intro i hi eq
    apply ne
    rw [←eq]
    change RangeMask pa 8 (pa + num i)
    exact ⟨by rw [a.loc hi]; omega,by rw [a.loc hi]; omega⟩
  refine ⟨by omega,?_,?_,?_,keep,?_⟩
  · intro j lo hi
    rw [show j = k by omega]
    exact wordQuiet o.booted eff a
  · rw [ok.next o]
    exact eff.fixed
  · intro j lo hi x low ne
    rw [show j = k by omega]
    exact keep x (.inl (by omega)) ne
  · intro x hx live
    rw [wordByte o.booted cov eff x hx]
    exact memStore_isSome _ _ _ _ live

end Direct

namespace Ramfs
variable {r : KernelRun} {k l i : Nat} {root ret dst : Word} {m : Ram}

private structure ClearedWords (r : KernelRun) (k l : Nat) (root dst : Word) (i : Nat) : Prop where
  dest : Reached r l root 0x206f84
  keep : ∀ j, j ≠ 1 → reg (stage r l) j = reg (stage r k) j
  flow : Flow r k l (HighRange dst (i*8) 4096)
  zero : ∀ j, i*8 ≤ j → j < 4096 → (r.state l).cpu.external[dst+num j]? = some 0

private theorem blockClearLoop (o : Ordinary r)
    (budget : Nat) (enough : 512 ≤ i+budget) (lt : i < 512)
    (map : Direct.Mapped r k root) (h : Reached r k root 0x206f70)
    (area : HighClear (r.state k).cpu.external dst 4096) (aligned : dst.toNat%4096 = 0)
    (base : reg (stage r k) 0 = dst+Direct.directOffset) (idx : reg (stage r k) 1 = num i) :
    ∃ l, ClearedWords r k l root dst i := by
  induction budget generalizing i k with
  | zero => omega
  | succ budget ih =>
    have hi := area.hi
    have lo := area.lo
    let pa := dst+num (i*8)
    have loc : pa.toNat = dst.toNat+i*8 := by
      unfold pa; rw [BitVec.toNat_add,wordValue (by omega),Nat.mod_eq_of_lt (by omega)]
    have upper : Direct.WordSpace (r.state k).cpu.external pa := by
      refine ⟨by omega,by omega,by omega,?_⟩
      intro j hj
      rw [show pa+num j = dst+num (i*8+j) by rw [←num_add,←BitVec.add_assoc]]
      exact area.live _ (by omega)
    obtain ⟨cpu,store⟩ := Direct.pageWordStore h map upper (by
      rw [idx,base,numShl _ _ (by omega),BitVec.add_assoc,BitVec.add_comm Direct.directOffset,
        ←BitVec.add_assoc])
    letI := binding r k
    have eff : EffectAt r k root cpu 0x206f78 pa (0#64) := store.toWriteEdge
    have step : quietResult r k cpu := eff.processor o.booted
    have a := step.atNext o store.ready store.pc h.covered
    have regs (j : BitVec 5) : reg (stage r (k+1)) j = reg (stage r k) j := by
      rw [step.next o]; exact store.regs j
    have storeFlow : Flow r k (k+1) (HighRange dst (i*8) 4096) :=
      (Direct.wordFlow o h.covered eff upper).allow (by
        intro x hx; unfold RangeMask at hx; exact ⟨by omega,by omega⟩)
    have b : Changed r (k+1) root 0x206f7b 1 (reg (stage r (k+1)) 1+1) :=
      inc64Step o a 0x48 0xc1 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
    have inc : reg (stage r (k+2)) 1 = num (i+1) := by
      rw [b.val,regs,idx]; exact num_add i 1
    obtain ⟨c,fl⟩ := cmp64Imm32Step o b.dest 0x48 0xf9 512 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
    have more : cc (stage r (k+3)) 5 = decide (i+1 < 512) := by
      rw [cc,fl,condHolds_5,cmpSpec_ZF]
      change (!(reg (stage r (k+2)) 1 == num 512)) = _
      rw [inc,Bool.eq_iff_iff,Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq]
      constructor
      · intro ne; have diff : i+1 ≠ 512 := fun eq => ne (congrArg num eq); omega
      · intro small eq
        have bad := congrArg BitVec.toNat eq
        rw [wordValue (by omega),wordValue (by decide)] at bad; omega
    have d := cond8 o c.dest 5 0xec _ more (by constructor; decide; decide; kernel_rfl) (by decide)
    have st := (b.still.trans c.still).trans d.still
    have flow := storeFlow.trans (.plain st)
    have kept (j : BitVec 5) (j1 : j ≠ 1) : reg (stage r (k+4)) j = reg (stage r k) j := by
      rw [d.regs,c.regs,b.other j j1,regs]
    have head (j : Nat) (ge : i*8 ≤ j) (ltj : j < (i+1)*8) :
        (r.state (k+4)).cpu.external[dst+num j]? = some 0 := by
      have high := (area.byte (j:=j) (by omega)).lo
      rw [st.high.ram _ (.inr high),Direct.wordByte o.booted h.covered eff _ (.inr (.inr high))]
      have eq : dst+num j = pa + BitVec.ofNat 64 (j-i*8) := by
        change _ = dst+num (i*8)+num (j-i*8)
        rw [BitVec.add_assoc,num_add,Nat.add_sub_of_le ge]
      rw [eq,memStore_getElem?_self_of_le _ _ _ (by decide) _ (by change j-i*8 < 8; omega)]
      simp [storedByte]
    by_cases next : i+1 < 512
    · rw [decide_eq_true next] at d
      have mp := flow.mapped map (by
        intro x hit hx; have hi : x.toNat < 0x21a00000 := hit.2; have := hx.1; omega)
      obtain ⟨l,res⟩ := ih (i:=i+1) (by omega) next mp d.dest (area.flow flow)
        ((kept 0 (by decide)).trans base) (by rw [d.regs,c.regs,inc])
      refine ⟨l,res.dest,fun j j1 => (res.keep j j1).trans (kept j j1),
        flow.trans (res.flow.allow fun _ hx => ⟨Nat.le_trans (by omega) hx.1,hx.2⟩),?_⟩
      intro j ge top
      by_cases small : j < (i+1)*8
      · refine (res.flow.frame _ (.inr (.inr (area.byte top).lo)) ?_).trans (head j ge small)
        intro bad
        have low := bad.1
        rw [BitVec.toNat_add,wordValue (by omega),Nat.mod_eq_of_lt (by omega)] at low; omega
      exact res.zero j (by omega) top
    · rw [decide_eq_false next] at d
      exact ⟨k+4,d.dest,kept,flow,fun j ge top => head j ge (by omega)⟩

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l : Nat} {root ret dst : Word}

private theorem padZero (o : Ordinary r) (h : Reached r k root 0x206f61) :
    Retained r k root 0x206f70 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have ok : ∀ q ∈ [0x66,0x66,0x66,0x66,0x66,0x66,0x2e], NopPrefix q := by simp [NopPrefix]
  have bytes : Slice 0x206f61 (encodeNopM [0x66,0x66,0x66,0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
    by constructor; decide; decide; kernel_rfl
  obtain ⟨t,step,e⟩ := plain h 0x206f70
    (nop_m_effect_step 0x206f61 [0x66,0x66,0x66,0x66,0x66,0x66,0x2e] ok (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) rfl rfl)
    (nop_m_effect_exact 0x206f61 [0x66,0x66,0x66,0x66,0x66,0x66,0x2e] ok (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) rfl rfl)
    h.pc bytes rfl rfl
  exact Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl)

private theorem zeroDirect (o : Ordinary r) (h : Reached r k root 0x206f4b) :
    Changed r k root 0x206f55 0 Direct.directOffset := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x206f55
    (mov_r64_imm64_effect_step 0x206f4b 0x48 0xb8 (by decide)
      (by unfold MovImmOpcode; decide) 0xffff800000000000)
    (mov_r64_imm64_effect_exact 0x206f4b 0x48 0xb8 (by decide)
      (by unfold MovImmOpcode; decide) 0xffff800000000000)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem kzero_page (o : Ordinary r) (h : Entering r k root 0x206f40 ret 1)
    (map : Direct.Mapped r k root) (area : HighClear (r.state k).cpu.external dst 4096)
    (aligned : dst.toNat%4096 = 0) (di : reg (stage r k) 7 = dst) :
    ∃ t, SyscallResult r k t root ret (reg (stage r k) 4) (dst+Direct.directOffset)
      (fun x => StackPart (reg (stage r k) 4) x ∨ RangeMask dst 4096 x) ∧
      ∀ j < 4096, (r.state t).cpu.external[dst+num j]? = some 0 := by
  have a := push o h.dest rfl h.stack.free.fst 0x55 (by unfold PushOpcode; decide) (by constructor; decide; decide; kernel_rfl)
  have front := pushFlow a (Nat.le_refl _)
  have b : Changed r (k+1) root 0x206f44 5 (reg (stage r (k+1)) 4) :=
    mov64RRStep o a.dest 0x48 0xe5 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have c : Changed r (k+2) root 0x206f47 1 (reg (stage r (k+2)) 7) :=
    mov64RRStep o b.dest 0x48 0xf9 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have d : Changed r (k+3) root 0x206f4b 1 (reg (stage r (k+3)) 1 >>> 32) :=
    (Trap.shr64Imm8Step o c.dest 0x48 0xe9 32 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)).1
  have e := zeroDirect o d.dest
  have v : Changed r (k+5) root 0x206f58 0 (reg (stage r (k+5)) 0 + reg (stage r (k+5)) 7) :=
    add64 o e.dest 0x48 0xf8 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨w,z,_⟩ := test64SelfStep o v.dest 0x48 0xc9 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have flag : cc (stage r (k+7)) 4 = false := by
    change cc _ 4 = decide (reg (stage r (k+6)) 1 = 0) at z
    rw [z,v.other 1 (by decide),e.other 1 (by decide),d.val,c.val,b.other 7 (by decide),a.regs 7 (by decide),di]
    apply decide_eq_false
    intro hit
    have eq := congrArg BitVec.toNat hit
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at eq
    change _ = 0 at eq
    have := area.lo; omega
  have y : Changed r (k+7) root 0x206f5f 0
      (if cc (stage r (k+7)) 4 then reg (stage r (k+7)) 7 else reg (stage r (k+7)) 0) :=
    cmov64 o w.dest 4 0x48 0xc7 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have f : Changed r (k+8) root 0x206f61 1 0 := xor32SelfStep o y.dest 0xc9 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have g := padZero o f.dest
  have pre := (((((((b.still.trans c.still).trans d.still).trans e.still).trans v.still).trans w.still).trans
    y.still).trans f.still).trans g.still
  have keep (j : BitVec 5) (j0 : j ≠ 0) (j1 : j ≠ 1) (j5 : j ≠ 5) :
      reg (stage r (k+10)) j = reg (stage r (k+1)) j := by
    rw [g.regs,f.other j j1,y.other j j0,w.regs,v.other j j0,e.other j j0,d.other j j1,c.other j j1,b.other j j5]
  have ax : reg (stage r (k+10)) 0 = dst+Direct.directOffset := by
    rw [g.regs,f.other 0 (by decide),y.val,flag,ite_eq_right (by decide),w.regs,v.val,e.val,e.other 7 (by decide),
      d.other 7 (by decide),c.other 7 (by decide),b.other 7 (by decide),a.regs 7 (by decide),di,BitVec.add_comm]
  have all := front.trans (.plain pre)
  have mp := all.mapped map (by
    intro x hit hx
    have lo : 0x1a00000 ≤ x.toNat := hit.1
    have := h.stack.words.first.hi; have := hx.2; omega)
  obtain ⟨l,loop⟩ := blockClearLoop (i:=0) o 512 (by decide) (by decide) mp g.dest
    (area.flow all) aligned ax (by rw [g.regs,f.val]; rfl)
  have safe : SafeClear (reg (stage r k) 4) dst 4096 :=
    .inr (by have := h.stack.words.first.hi; have := area.lo; omega)
  have body : Flow r (k+1) l (RangeMask dst 4096) := (Flow.plain pre).trans loop.flow
  have ws := (h.stack.push a).words
  rw [a.ptr] at ws
  have ptr : reg (stage r l) 4 = reg (stage r k) 4-8 := by
    rw [loop.keep 4 (by decide),keep 4 (by decide) (by decide) (by decide),a.ptr]
  have pop0 := pop o loop.dest ptr (afterClear body ws.first (by have := sub8Bound a.entry; omega) safe)
    0x5d (by unfold PopOpcode; decide) (by decide) (by constructor; decide; decide; kernel_rfl)
  have rr := ws.rest.first
  rw [BitVec.sub_add_cancel] at rr
  have pop1 := leave o pop0.dest (pop0.ptr.trans (BitVec.sub_add_cancel _ _))
    ((afterClear body rr (Nat.le_refl _) safe).move pop0.below) h.low (by constructor; decide; decide; kernel_rfl)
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
    exact (ep.high.ram _ (.inr (area.byte hj).lo)).trans (loop.zero j (Nat.zero_le _) hj)

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k : Nat} {root : Word}
private theorem bitAdd (o : Ordinary r) (h : Reached r k root 0x203692) :
    Changed r k root 0x203699 7 (reg (stage r k) 7 + num 4096) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x203699
    (add_r64_imm32_effect_step 0x203692 0x48 0xc7 4096 (by decide) rfl rfl)
    (add_r64_imm32_effect_exact 0x203692 0x48 0xc7 4096 (by decide) rfl rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l n i : Nat} {root p word base : Word}

private theorem bitShift (o : Ordinary r) (h : Reached r k root 0x203686) :
    Changed r k root 0x203689 9
      (reg (stage r k) 9 <<< shiftCount 64 ((reg (stage r k) 1).setWidth 8)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x203689
    (shl_r64_cl_effect_step 0x203686 0x49 0xe1 (by decide) rfl rfl)
    (shl_r64_cl_effect_exact 0x203686 0x49 0xe1 (by decide) rfl rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

private theorem bitTest (o : Ordinary r) (h : Reached r k root 0x203689) :
    Retained r k root 0x20368d ∧
    cc (stage r (k+1)) 3 = !(reg (stage r k) 8).getLsbD (bitOffset (reg (stage r k) 1)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x20368d
    (bt_r64_r64_effect_step 0x203689 0x49 (by decide) 0xc8 rfl)
    (bt_r64_r64_effect_exact 0x203689 0x49 (by decide) 0xc8 rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [cc,condHolds_3,(Fetched.result step o).next o]
  exact congrArg Bool.not e.flags.1

private theorem testCl (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0xf6,0xc1,0x03]) :
    Retained r k root (p+3) ∧
    cc (stage r (k+1)) 4 = (((reg (stage r k) 1).setWidth 8 &&& 3) == 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+3)
    (test_r8_imm8_low_effect_step p 0xc1 3 rfl rfl (by decide))
    (test_r8_imm8_low_effect_exact p 0xc1 3 rfl rfl (by decide))
    h.pc part rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.flags,.rip]; simp) rfl),?_⟩
  rw [cc,condHolds_4,(Fetched.result step o).next o]
  exact e.flags.2.2.2.1

private theorem missingBit (w : Word) (ne : w ≠ 0xffffffffffffffff) :
    ∃ j < 64, w.getLsbD j = false := by
  apply Classical.byContradiction
  intro h
  apply ne
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have ones : (0xffffffffffffffff : Word).getLsbD j = true :=
    (by decide +kernel : ∀ i : Fin 64, (0xffffffffffffffff : Word).getLsbD i.val = true) ⟨j,hj⟩
  rw [ones]
  cases eq : w.getLsbD j
  · exact False.elim (h ⟨j,hj,eq⟩)
  · rfl

private structure FreeBit (r : KernelRun) (k l : Nat) (root word base : Word) (j : Nat) : Prop where
  pc : Reached r l root 0x2036c0
  still : Still r k l
  regs : ∀ q, q ≠ 1 → q ≠ 7 → q ≠ 9 → reg (stage r l) q = reg (stage r k) q
  lt : j < 64
  clear : word.getLsbD j = false
  bit : reg (stage r l) 1 = num j
  mask : reg (stage r l) 9 = (1#64 <<< j)
  addr : reg (stage r l) 7 = base+num (j*4096)

private theorem scanBits (o : Ordinary r) (budget : Nat) (enough : 64 ≤ i+budget)
    (free : ∃ j < 64, i ≤ j ∧ word.getLsbD j = false)
    (h : Reached r k root 0x203680) (cx : reg (stage r k) 1 = num i)
    (di : reg (stage r k) 7 = base+num (i*4096)) (r8 : reg (stage r k) 8 = word) :
    ∃ l j, FreeBit r k l root word base j := by
  induction budget generalizing k i with
  | zero => obtain ⟨_,_,_,_⟩ := free; omega
  | succ budget ih =>
    obtain ⟨j,hj,le,clear⟩ := free
    obtain ⟨a,_⟩ := highConstant o h 0xb9 (by unfold MovImmOpcode; decide) 1 (by constructor; decide; decide; kernel_rfl)
    change Changed r k root 0x203686 9 (1#64) at a
    have c := bitShift o a.dest
    obtain ⟨d,z⟩ := bitTest o c.dest
    have shift : shiftCount 64 ((num i).setWidth 8) = i := by
      change ((num i).setWidth 8).toNat%64 = _
      rw [BitVec.toNat_setWidth,wordValue (by omega)]; omega
    have cx2 : reg (stage r (k+2)) 1 = num i := by rw [c.other 1 (by decide),a.other 1 (by decide),cx]
    have flag : cc (stage r (k+3)) 3 = !word.getLsbD i := by
      rw [z,c.other 8 (by decide),a.other 8 (by decide),r8,cx2,bitOffset,wordValue (by omega),Nat.mod_eq_of_lt (by omega)]
    have e := cond8 o d.dest 3 0x31 _ flag (by constructor; decide; decide; kernel_rfl) (by decide)
    have keep (q : BitVec 5) (q9 : q ≠ 9) : reg (stage r (k+4)) q = reg (stage r k) q := by
      rw [e.regs,d.regs,c.other q q9,a.other q q9]
    have st := ((a.still.trans c.still).trans d.still).trans e.still
    cases test : word.getLsbD i with
    | false =>
      have hit := e.dest
      rw [test] at hit
      refine ⟨k+4,i,hit,st,fun q _ _ q9 => keep q q9,by omega,test,
        (keep 1 (by decide)).trans cx,?_,(keep 7 (by decide)).trans di⟩
      rw [e.regs,d.regs,c.val,a.val,a.other 1 (by decide),cx,shift]
    | true =>
      have later : i < j := by
        have diff : i ≠ j := fun eq => by rw [eq,clear] at test; contradiction
        omega
      have pc := e.dest
      rw [test] at pc
      have f : Changed r (k+4) root 0x203692 1 (reg (stage r (k+4)) 1+1) :=
        inc64Step o pc 0x48 0xc1 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
      have g := bitAdd o f.dest
      obtain ⟨u,fl⟩ := Dispatch.cmp64Imm8Step o g.dest 0x48 0xf9 64 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
      have next : reg (stage r (k+6)) 1 = num (i+1) := by
        rw [g.other 1 (by decide),f.val,keep 1 (by decide),cx]; exact num_add i 1
      have more : cc (stage r (k+7)) 5 = true := by
        rw [cc,fl,condHolds_5,cmpSpec_ZF]
        change (!(reg (stage r (k+6)) 1 == num 64)) = true
        rw [next,Bool.not_eq_true',beq_eq_false_iff_ne]
        intro eq; have bad := congrArg BitVec.toNat eq
        rw [wordValue (by omega),wordValue (by decide)] at bad; omega
      have v := cond8 o u.dest 5 0xe1 _ more (by constructor; decide; decide; kernel_rfl) (by decide)
      have regs (q : BitVec 5) (q1 : q ≠ 1) (q7 : q ≠ 7) (q9 : q ≠ 9) :
          reg (stage r (k+8)) q = reg (stage r k) q := by
        rw [v.regs,u.regs,g.other q q7,f.other q q1,keep q q9]
      obtain ⟨l,z,b⟩ := ih (i:=i+1) (by omega) ⟨j,hj,later,clear⟩ v.dest
        (by rw [v.regs,u.regs,next])
        (by rw [v.regs,u.regs,g.val,f.other 7 (by decide),keep 7 (by decide),di,BitVec.add_assoc,num_add]
            exact congrArg (base+·) (congrArg num (by omega)))
        ((regs 8 (by decide) (by decide) (by decide)).trans r8)
      exact ⟨l,z,b.pc,((((st.trans f.still).trans g.still).trans u.still).trans v.still).trans b.still,
        fun q q1 q7 q9 => (b.regs q q1 q7 q9).trans (regs q q1 q7 q9),
        b.lt,b.clear,b.bit,b.mask,b.addr⟩

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k : Nat} {root p : Word}
private theorem lowConstant (o : Ordinary r) (h : Reached r k root p) (op : UInt8)
    (hop : MovImmOpcode op) (imm : BitVec 32)
    (part : Slice p (op :: immBytes 32 imm)) :
    Changed r k root (p+5) (gprNumber 0 0 (opcodeReg op)) (imm.setWidth 64) ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+5)
    (mov_r32_imm32_effect_step p op hop imm)
    (mov_r32_imm32_effect_exact p op hop imm) h.pc part rfl rfl
  refine ⟨?_,?_⟩
  · exact Fetched.change step o e.writes fun j ne =>
      e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by change _ ∉ [Component.reg _,.rip]; simp) rfl

private theorem groupShift (o : Ordinary r) (h : Reached r k root 0x20366b) :
    Changed r k root 0x20366f 7 (reg (stage r k) 7 <<< 18) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x20366f
    (shl_r64_imm8_effect_step 0x20366b 0x48 0xe7 18 (by decide) rfl rfl)
    (shl_r64_imm8_effect_exact 0x20366b 0x48 0xe7 18 (by decide) rfl rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

private theorem hintShift (o : Ordinary r) (h : Reached r k root 0x2036d2) :
    Changed r k root 0x2036d6 14 (reg (stage r k) 14 <<< 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x2036d6
    (shl_r64_imm8_effect_step 0x2036d2 0x49 0xe6 6 (by decide) rfl rfl)
    (shl_r64_imm8_effect_exact 0x2036d2 0x49 0xe6 6 (by decide) rfl rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

private theorem wrapShift (o : Ordinary r) (h : Reached r k root 0x2036d9) :
    Changed r k root 0x2036dd 2 (reg (stage r k) 2 <<< 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x2036dd
    (shl_r64_imm8_effect_step 0x2036d9 0x48 0xe2 6 (by decide) rfl rfl)
    (shl_r64_imm8_effect_exact 0x2036d9 0x48 0xe2 6 (by decide) rfl rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem groupBase (o : Ordinary r) (h : Reached r k root 0x20366f)
    (rd : Backed (r.state k).cpu.external 0x20d000 8) :
    Changed r k root 0x203676 7 (reg (stage r k) 7 + pool (r.state k).cpu.external) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x203676
    (add_r64_m64_effect_step_data 0x20366f 0x48 (by decide) 7 (.rip 0x998a) (by decide) rfl rfl)
    (add_r64_m64_effect_exact_data 0x20366f 0x48 (by decide) 7 (.rip 0x998a) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ (by constructor; decide; decide; kernel_rfl) rfl rfl
  have val : reg t 7 = reg (stage r k) 7 + memLoad (stage r k).external 0x20d000 64 := e.writes
  rw [Backed.load (n:=64) rd,stage_ram] at val
  exact Fetched.change step o val fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

private theorem padBits (o : Ordinary r) (h : Reached r k root 0x203678) :
    Retained r k root 0x203680 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have ok : ∀ q ∈ [], NopPrefix q := by simp
  have bytes : Slice 0x203678 (encodeNopM [] (.sib 0 (some 0) 0 (.d32 0))) :=
    by constructor; decide; decide; kernel_rfl
  obtain ⟨t,step,e⟩ := plain h 0x203680
    (nop_m_effect_step 0x203678 [] ok (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) rfl rfl)
    (nop_m_effect_exact 0x203678 [] ok (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) rfl rfl)
    h.pc bytes rfl rfl
  exact Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl)

private theorem padWords (o : Ordinary r) (h : Reached r k root 0x20363b) :
    Retained r k root 0x203640 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have ok : ∀ q ∈ [], NopPrefix q := by simp
  have bytes : Slice 0x20363b (encodeNopM [] (.sib 0 (some 0) 0 (.d8 0))) :=
    by constructor; decide; decide; kernel_rfl
  obtain ⟨t,step,e⟩ := plain h 0x203640
    (nop_m_effect_step 0x20363b [] ok (by decide) (.sib 0 (some 0) 0 (.d8 0)) (by decide) rfl rfl)
    (nop_m_effect_exact 0x20363b [] ok (by decide) (.sib 0 (some 0) 0 (.d8 0)) (by decide) rfl rfl)
    h.pc bytes rfl rfl
  exact Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl)

private theorem wordAdd (o : Ordinary r) (h : Reached r k root 0x203708) :
    Changed r k root 0x20370c 3 (reg (stage r k) 3 + num 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x20370c
    (add_r64_imm8_effect_step 0x203708 0x48 0xc3 64 (by decide) rfl rfl)
    (add_r64_imm8_effect_exact 0x203708 0x48 0xc3 64 (by decide) rfl rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l n i u j : Nat} {root p word base : Word} {m : Ram}

def groupAt (i : Nat) := num (0x429300+8*i)
def bitmapWord (m : Ram) (i : Nat) := memLoad m (groupAt i) 64
def wrap (m : Ram) (u : Nat) :=
  if hint m + u < wordCount m then 0 else wordCount m
def scanGroup (m : Ram) (u : Nat) := hint m + u - wrap m u

private theorem groupLoc (i : Nat) (bd : i < 262144) :
    (groupAt i).toNat = 0x429300+8*i := wordValue (by omega)

private theorem wrapBound (cur : hint m < wordCount m) (lt : u < wordCount m) :
    scanGroup m u < wordCount m ∧ wrap m u ≤ hint m + u := by
  unfold scanGroup wrap; split <;> omega

def ScanRegs : List (BitVec 5) := [3,4,5,10,12,13,15]

private structure GroupHead (r : KernelRun) (k : Nat) (root : Word) (m : Ram) (u : Nat) : Prop where
  pc : Reached r k root 0x203640
  equal : ∀ (a : Word) (n : Nat), a.toNat+n/8 ≤ 0x1600000 →
    memLoad (r.state k).cpu.external a n = memLoad m a n
  live : Resident (r.state k).cpu.external
  boot : Backed (r.state k).cpu.external 0x20d000 8
  bound : hint m < wordCount m
  lt : u < wordCount m
  mul : reg (stage r k) 3 = num (u*64)
  idx : reg (stage r k) 12 = num u
  top : reg (stage r k) 15 = num (wordCount m)

private structure GroupValue (r : KernelRun) (k l : Nat) (root : Word) (m : Ram) (u : Nat) : Prop where
  pc : Reached r l root (if bitmapWord m (scanGroup m u) = 0xffffffffffffffff then 0x2036b0 else 0x203668)
  still : Still r k l
  keep : ∀ j, j ∈ ScanRegs → reg (stage r l) j = reg (stage r k) j
  offset : reg (stage r l) 2 = num (wrap m u)
  word : reg (stage r l) 6 = num (scanGroup m u)
  bits : reg (stage r l) 8 = bitmapWord m (scanGroup m u)
  start : reg (stage r l) 14 = num (hint m)

private theorem scanLoad (o : Ordinary r) (s : GroupHead r k root m u) :
    GroupValue r k (k+9) root m u := by
  have counts : wordCount m ≤ 262144 := Nat.min_le_right _ _
  have hnt := s.bound
  have idx := s.lt
  have a : Changed r k root 0x203647 14 (memLoad (r.state k).cpu.external 0x4292e8 64) :=
    Dispatch.load64Step o s.pc 0x4c (by decide) 6 (.rip 0x225ca1) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
      (by rfl) (s.live.backed (by decide) (by decide))
  have start : reg (stage r (k+1)) 14 = num (hint m) := by
    rw [a.val,s.equal _ _ (by decide)]; simp [hint,num]
  have b : Changed r (k+1) root 0x20364b 6
      (reg (stage r (k+1)) 14 + (reg (stage r (k+1)) 12 <<< 0) + 0) :=
    lea64Step o a.dest 0x4b (by decide) 6 (.sib 14 (some 12) 0 .none) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have sum : reg (stage r (k+2)) 6 = num (hint m+u) := by
    rw [b.val,start,a.other 12 (by decide),s.idx,←num_add]; simp
  obtain ⟨c,fl⟩ := cmp64RRStep o b.dest 0x4c 0xfe (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨d,fd⟩ := lowConstant o c.dest 0xba (by unfold MovImmOpcode; decide) 0 (by constructor; decide; decide; kernel_rfl)
  change Changed r (k+3) root 0x203653 2 0 at d
  have flag : cc (stage r (k+4)) 3 = !decide (hint m + u < wordCount m) := by
    rw [cc,fd,fl,condHolds_3]
    change (!decide ((reg (stage r (k+2)) 6).toNat < (reg (stage r (k+2)) 15).toNat)) = _
    rw [sum,b.other 15 (by decide),a.other 15 (by decide),s.top,wordValue (by omega),wordValue (by omega)]
  have e : Changed r (k+4) root 0x203657 2
      (if cc (stage r (k+4)) 3 then reg (stage r (k+4)) 15 else reg (stage r (k+4)) 2) :=
    cmov64 o d.dest 3 0x49 0xd7 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have adj : reg (stage r (k+5)) 2 = num (wrap m u) := by
    rw [e.val,flag,d.val,d.other 15 (by decide),c.regs,b.other 15 (by decide),a.other 15 (by decide),s.top,wrap]
    by_cases h : hint m + u < wordCount m
    · rw [decide_eq_true h,ite_eq_left h]; rfl
    · rw [decide_eq_false h,ite_eq_right h]; rfl
  obtain ⟨f,_⟩ := sub64RR o e.dest 0x48 0xd6 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨small,bd⟩ := wrapBound hnt idx
  have si : reg (stage r (k+6)) 6 = num (scanGroup m u) := by
    have z : reg (stage r (k+6)) 6 = reg (stage r (k+5)) 6 - reg (stage r (k+5)) 2 := f.val
    rw [z,e.other 6 (by decide),d.other 6 (by decide),c.regs,sum,adj,numSub (by omega) bd]; rfl
  have pre := ((((a.still.trans b.still).trans c.still).trans d.still).trans e.still).trans f.still
  have loc := groupLoc (scanGroup m u) (by omega)
  have g : Changed r (k+6) root 0x203662 8 (bitmapWord (r.state (k+6)).cpu.external (scanGroup m u)) :=
    Dispatch.load64Step o f.dest 0x4c (by decide) 0 (.abs (some 6) 3 0x429300) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
      (by change (reg (stage r (k+6)) 6 <<< 3) + num 0x429300 = _
          rw [si,numShl _ _ (by omega),num_add,groupAt]; exact congrArg num (by omega))
      ((s.live.flow (P:=fun _ => False) (.plain pre)).backed (by omega) (by omega))
  have bits : reg (stage r (k+7)) 8 = bitmapWord m (scanGroup m u) := by
    rw [g.val,bitmapWord,stillMemLoadEq pre _ _ (by omega),s.equal _ _ (by omega)]; rfl
  obtain ⟨v,flv⟩ := Dispatch.cmp64Imm8Step o g.dest 0x49 0xf8 0xff (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have same : cc (stage r (k+8)) 4 = decide (bitmapWord m (scanGroup m u) = 0xffffffffffffffff) := by
    rw [cc,flv,condHolds_4,cmpSpec_ZF]
    change decide (reg (stage r (k+7)) 8 = (0xffffffffffffffff:Word)) = _
    rw [bits]
  have w := cond8 o v.dest 4 0x48 _ same (by constructor; decide; decide; kernel_rfl) (by decide)
  refine ⟨?_,((pre.trans g.still).trans v.still).trans w.still,?_,?_,?_,?_,?_⟩
  · split
    · rename_i eq; rw [decide_eq_true eq] at w; exact w.dest
    · rename_i ne; rw [decide_eq_false ne] at w; exact w.dest
  · intro j hj
    have ne : j ≠ 2 ∧ j ≠ 6 ∧ j ≠ 8 ∧ j ≠ 14 :=
      (by decide +kernel : ∀ j, j ∈ ScanRegs → j ≠ 2 ∧ j ≠ 6 ∧ j ≠ 8 ∧ j ≠ 14) j hj
    rw [w.regs,v.regs,g.other j ne.2.2.1,f.other j ne.2.1,e.other j ne.1,d.other j ne.1,c.regs,
      b.other j ne.2.1,a.other j ne.2.2.2]
  · rw [w.regs,v.regs,g.other 2 (by decide),f.other 2 (by decide),adj]
  · rw [w.regs,v.regs,g.other 6 (by decide),si]
  · rw [w.regs,v.regs,bits]
  · rw [w.regs,v.regs,g.other 14 (by decide),f.other 14 (by decide),e.other 14 (by decide),
      d.other 14 (by decide),c.regs,b.other 14 (by decide),start]

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l u i : Nat} {root : Word} {m : Ram}

def allocRegs : List (BitVec 5) := [4,5,10,13,15]

structure PickedBlock (r : KernelRun) (l : Nat) (root : Word) (m : Ram) (u j : Nat) : Prop where
  pc : Reached r l root 0x2036c0
  index : u < wordCount m
  lt : j < 64
  clear : (bitmapWord m (scanGroup m u)).getLsbD j = false
  mask : reg (stage r l) 9 = (1#64 <<< j)
  bit : reg (stage r l) 1 = num j
  addr : reg (stage r l) 7 = blockAddr m (scanGroup m u * 64 + j + 1) 0
  offset : reg (stage r l) 2 = num (wrap m u)
  word : reg (stage r l) 6 = num (scanGroup m u)
  bits : reg (stage r l) 8 = bitmapWord m (scanGroup m u)
  start : reg (stage r l) 14 = num (hint m)
  mul : reg (stage r l) 3 = num (u*64)

def Exhausted (m : Ram) := ∀ b, b ≠ 0 → b ≤ capacity m → marked m b

structure BitmapSearch (r : KernelRun) (k l : Nat) (root : Word) (m : Ram) : Prop where
  still : Still r k l
  keep : ∀ q, q ∈ allocRegs → reg (stage r l) q = reg (stage r k) q
  result : (Reached r l root 0x203715 ∧ Exhausted m) ∨ ∃ u j, PickedBlock r l root m u j

private theorem useGroup (o : Ordinary r) (s : GroupHead r k root m u)
    (v : GroupValue r k l root m u)
    (ne : bitmapWord m (scanGroup m u) ≠ 0xffffffffffffffff) :
    ∃ t, BitmapSearch r k t root m := by
  have pc := v.pc
  rw [ite_eq_right ne] at pc
  have a : Changed r l root 0x20366b 7 (reg (stage r l) 6) :=
    mov64RRStep o pc 0x48 0xf7 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have c := groupShift o a.dest
  have st := (v.still.trans a.still).trans c.still
  have d := groupBase o c.dest (by
    refine ⟨s.boot.lo,s.boot.hi,?_⟩
    intro j hj
    rw [st.frame _ (by rw [Pipes.small_add (by change 0x20d000+j < 0x1600000; omega)]
                       change 0x20d000+j < 0x1600000; omega)]
    exact s.boot.live j hj)
  have e : Changed r (l+3) root 0x203678 1 0 := xor32SelfStep o d.dest 0xc9 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have f := padBits o e.dest
  have before := ((st.trans d.still).trans e.still).trans f.still
  have keep (q : BitVec 5) (q1 : q ≠ 1) (q7 : q ≠ 7) :
      reg (stage r (l+5)) q = reg (stage r l) q := by
    rw [f.regs,e.other q q1,d.other q q7,c.other q q7,a.other q q7]
  let group := scanGroup m u
  let base := pool m + num (group*262144)
  have small := (wrapBound s.bound s.lt).1
  have cap : wordCount m ≤ 262144 := Nat.min_le_right _ _
  have addr : reg (stage r (l+5)) 7 = base + num (0*4096) := by
    rw [f.regs,e.other 7 (by decide),d.val,c.val,a.val,v.word,numShl _ _ (by omega),
      pool,stillMemLoadEq st _ _ (by decide),s.equal _ _ (by decide),BitVec.add_comm]
    exact (BitVec.add_zero base).symm
  obtain ⟨j,lt,free⟩ := missingBit _ ne
  obtain ⟨t,b,hit⟩ := scanBits o (i:=0) (word:=bitmapWord m group) 64 (by decide)
    ⟨j,lt,Nat.zero_le _,free⟩ f.dest (by rw [f.regs,e.val]; rfl) addr
    ((keep 8 (by decide) (by decide)).trans v.bits)
  have regs (q : BitVec 5) (q1 : q ≠ 1) (q7 : q ≠ 7) (q9 : q ≠ 9) :
      reg (stage r t) q = reg (stage r l) q := (hit.regs q q1 q7 q9).trans (keep q q1 q7)
  refine ⟨t,before.trans hit.still,?_,.inr ⟨u,b,hit.pc,s.lt,hit.lt,hit.clear,hit.mask,hit.bit,?_,
    (regs 2 (by decide) (by decide) (by decide)).trans v.offset,
    (regs 6 (by decide) (by decide) (by decide)).trans v.word,
    (regs 8 (by decide) (by decide) (by decide)).trans v.bits,
    (regs 14 (by decide) (by decide) (by decide)).trans v.start,
    (regs 3 (by decide) (by decide) (by decide)).trans ((v.keep 3 (by decide)).trans s.mul)⟩⟩
  · intro q hq
    have z := (by decide +kernel : ∀ q, q ∈ allocRegs → q ≠ 1 ∧ q ≠ 7 ∧ q ≠ 9 ∧ q ∈ ScanRegs) q hq
    rw [regs q z.1 z.2.1 z.2.2.1,v.keep q z.2.2.2]
  · rw [hit.addr,blockAddr]
    unfold base group
    rw [BitVec.add_assoc,num_add]
    exact congrArg (pool m+·) (congrArg num (by omega))

private theorem everyGroup (cur : hint m < wordCount m) (lt : i < wordCount m) :
    ∃ u < wordCount m, scanGroup m u = i := by
  by_cases h : hint m ≤ i
  · refine ⟨i-hint m,by omega,?_⟩; unfold scanGroup wrap; split <;> omega
  · refine ⟨wordCount m-hint m+i,by omega,?_⟩; unfold scanGroup wrap; split <;> omega

private theorem allTaken (cur : hint m < wordCount m)
    (full : ∀ u < wordCount m, bitmapWord m (scanGroup m u) = 0xffffffffffffffff) :
    Exhausted m := by
  intro b nz ok
  unfold capacity at ok
  obtain ⟨u,lt,eq⟩ := everyGroup (i:=(b-1)/64) cur (by omega)
  change (bitmapWord m ((b-1)/64)).getLsbD ((b-1)%64) = true
  rw [←eq,full u lt]
  exact (by decide +kernel : ∀ i : Fin 64, (0xffffffffffffffff : Word).getLsbD i.val = true)
    ⟨(b-1)%64,by omega⟩

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l u j : Nat} {root : Word} {m : Ram}

private theorem searchGroups (o : Ordinary r) (fuel : Nat) (enough : wordCount m ≤ u+fuel)
    (s : GroupHead r k root m u)
    (full : ∀ i < u, bitmapWord m (scanGroup m i) = 0xffffffffffffffff) :
    ∃ t, BitmapSearch r k t root m := by
  induction fuel generalizing k u with
  | zero => have := s.lt; omega
  | succ fuel ih =>
    have v := scanLoad o s
    by_cases eq : bitmapWord m (scanGroup m u) = 0xffffffffffffffff
    case neg => exact useGroup o s v eq
    have pc := v.pc
    rw [ite_eq_left eq] at pc
    have a : Changed r (k+9) root 0x2036b5 1 4 :=
      mov32Imm32Step o pc 0xb9 (by unfold MovImmOpcode; decide) 4 (by constructor; decide; decide; kernel_rfl)
    obtain ⟨b,z⟩ := testCl o a.dest (by constructor; decide; decide; kernel_rfl)
    have test : cc (stage r (k+11)) 4 = true := by rw [z,a.val]; rfl
    have c := cond8 o b.dest 4 0x4b _ test (by constructor; decide; decide; kernel_rfl) (by decide)
    have d : Changed r (k+12) root 0x203708 12 (reg (stage r (k+12)) 12+1) :=
      inc64Step o c.dest 0x49 0xc4 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
    have e := wordAdd o d.dest
    obtain ⟨f,fl⟩ := cmp64RRStep o e.dest 0x4d 0xfc (by decide) rfl (by constructor; decide; decide; kernel_rfl)
    have next : reg (stage r (k+14)) 12 = num (u+1) := by
      rw [e.other 12 (by decide),d.val,c.regs,b.regs,a.other 12 (by decide),v.keep 12 (by decide),s.idx]
      exact num_add _ _
    have top : reg (stage r (k+14)) 15 = num (wordCount m) := by
      rw [e.other 15 (by decide),d.other 15 (by decide),c.regs,b.regs,a.other 15 (by decide),
        v.keep 15 (by decide),s.top]
    have le := s.lt
    have bd : wordCount m ≤ 262144 := Nat.min_le_right _ _
    have more : cc (stage r (k+15)) 5 = decide (u+1 < wordCount m) := by
      rw [cc,fl,condHolds_5,cmpSpec_ZF]
      change (!(reg (stage r (k+14)) 12 == reg (stage r (k+14)) 15)) = _
      rw [next,top,Bool.eq_iff_iff,Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq]
      constructor
      · intro ne
        have diff : u+1 ≠ wordCount m := fun eq => ne (congrArg num eq)
        omega
      · intro lt bad
        have diff := congrArg BitVec.toNat bad
        rw [wordValue (by omega),wordValue (by omega)] at diff; omega
    have g := cond32 o f.dest 5 0xffffff2b _ more (by constructor; decide; decide; kernel_rfl) (by decide)
    have st := ((((((v.still.trans a.still).trans b.still).trans c.still).trans d.still).trans
      e.still).trans f.still).trans g.still
    have keep (q : BitVec 5) (hq : q ∈ allocRegs) :
        reg (stage r (k+16)) q = reg (stage r k) q := by
      have ne := (by decide +kernel : ∀ q, q ∈ allocRegs → q ≠ 1 ∧ q ≠ 3 ∧ q ≠ 12 ∧ q ∈ ScanRegs) q hq
      rw [g.regs,f.regs,e.other q ne.2.1,d.other q ne.2.2.1,c.regs,b.regs,a.other q ne.1,v.keep q ne.2.2.2]
    have all (i : Nat) (lt : i < u+1) : bitmapWord m (scanGroup m i) = 0xffffffffffffffff := by
      by_cases last : i = u
      · rw [last]; exact eq
      · exact full i (by omega)
    by_cases left : u+1 < wordCount m
    · have dest := g.dest
      rw [decide_eq_true left] at dest
      have new : GroupHead r (k+16) root m (u+1) := by
        refine ⟨dest,fun a n hi => (stillMemLoadEq st a n hi).trans (s.equal a n hi),
          s.live.flow (P:=fun _ => False) (.plain st),?_,s.bound,left,?_,
          by rw [g.regs,f.regs,next],by rw [g.regs,f.regs,top]⟩
        · refine ⟨s.boot.lo,s.boot.hi,?_⟩
          intro j hj
          rw [st.frame _ (by rw [Pipes.small_add (by change 0x20d000+j < 0x1600000; omega)]
                             change 0x20d000+j < 0x1600000; omega)]
          exact s.boot.live j hj
        · rw [g.regs,f.regs,e.val,d.other 3 (by decide),c.regs,b.regs,a.other 3 (by decide),
            v.keep 3 (by decide),s.mul,num_add]
          exact congrArg num (by omega)
      obtain ⟨t,res⟩ := ih (by omega) new all
      exact ⟨t,st.trans res.still,fun q h => (res.keep q h).trans (keep q h),res.result⟩
    · rw [decide_eq_false left] at g
      exact ⟨k+16,st,keep,.inl ⟨g.dest,allTaken s.bound (fun i lt => all i (by omega))⟩⟩

theorem block_alloc_search (o : Ordinary r) (h : Reached r k root 0x203640)
    (live : Resident (r.state k).cpu.external) (boot : Backed (r.state k).cpu.external 0x20d000 8)
    (cur : hint (r.state k).cpu.external < wordCount (r.state k).cpu.external)
    (bx : reg (stage r k) 3 = 0) (r12 : reg (stage r k) 12 = 0)
    (r15 : reg (stage r k) 15 = num (wordCount (r.state k).cpu.external)) :
    ∃ t, BitmapSearch r k t root (r.state k).cpu.external :=
  searchGroups o (u:=0) (wordCount (r.state k).cpu.external) (by omega)
    ⟨h,fun _ _ _ => rfl,live,boot,cur,by omega,bx,r12,r15⟩ (by intro i hi; omega)

theorem PickedBlock.available (hit : PickedBlock r l root m u j) (cur : hint m < wordCount m) :
    let b := scanGroup m u * 64 + j + 1
    b ≠ 0 ∧ b ≤ capacity m ∧ ¬ marked m b := by
  have small := (wrapBound cur hit.index).1
  have lt := hit.lt
  refine ⟨by omega,by unfold capacity; omega,?_⟩
  unfold marked
  rw [show (scanGroup m u * 64 + j + 1 - 1) / 64 = scanGroup m u by omega,
    show (scanGroup m u * 64 + j + 1 - 1) % 64 = j by omega]
  change ¬ (bitmapWord m (scanGroup m u)).getLsbD j = true
  rw [hit.clear]; decide

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l u n d off : Nat} {root sp p a w : Word} {i : Slot} {m m' : Ram}

private theorem loadKeep (o : Ordinary r) (h : Reached r k root p)
    (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (dst : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB)
    (part : Slice p (rex :: 0x8b :: am.modrm dst :: am.tail))
    (eq : am.addr (stage r k) (p + num (3 + am.tail.length)) = a)
    (rd : Backed (r.state k).cpu.external a 8) :
    Changed r k root (p + num (3 + am.tail.length))
      (gprNumber 0 (rexR rex.toBitVec) dst) (memLoad (r.state k).cpu.external a 64) ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [←eq] at rd ⊢
  have b := rd.busData
  obtain ⟨t, step, e⟩ := plain h (p + num (3 + am.tail.length))
    (mov_r64_m64_effect_step_data p rex hrex dst am hv hx hb)
    (mov_r64_m64_effect_exact_data p rex hrex dst am hv hx hb)
    ⟨h.pc, b.limit, b⟩ part rfl rfl
  have hval : reg t (gprNumber 0 (rexR rex.toBitVec) dst) =
      memLoad (r.state k).cpu.external (am.addr (stage r k) (p + num (3 + am.tail.length))) 64 := by
    have w : reg t (gprNumber 0 (rexR rex.toBitVec) dst) =
        memLoad (stage r k).external (am.addr (stage r k) (p + num (3 + am.tail.length))) 64 := e.writes
    rw [w, Backed.load (n := 64) b, stage_ram]
  refine ⟨?_,?_⟩
  · exact Fetched.change step o hval (fun j ne =>
      e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _,.rip]; simp; exact ne) rfl)
  · rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by change _ ∉ [Component.reg _,.rip]; simp) rfl

private theorem padPicked (o : Ordinary r) (h : Reached r k root 0x203731) :
    Retained r k root 0x203740 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have ok : ∀ q ∈ [0x66,0x66,0x66,0x66,0x66,0x66,0x2e], NopPrefix q := by simp [NopPrefix]
  have bytes : Slice 0x203731 (encodeNopM [0x66,0x66,0x66,0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
    by constructor; decide; decide; kernel_rfl
  obtain ⟨t,step,e⟩ := plain h 0x203740
    (nop_m_effect_step 0x203731 [0x66,0x66,0x66,0x66,0x66,0x66,0x2e] ok (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) rfl rfl)
    (nop_m_effect_exact 0x203731 [0x66,0x66,0x66,0x66,0x66,0x66,0x2e] ok (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) rfl rfl)
    h.pc bytes rfl rfl
  exact Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl)

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l u n d off j : Nat} {root sp p a w src v : Word} {i : Slot} {m m' : Ram}

private theorem loadLocal (o : Ordinary r) (h : Reached r k root p)
    (bp : reg (stage r k) 5 = sp+40) (c : Contains (r.state k).cpu.external (localAt sp j) v)
    (rex : UInt8) (hr : RexWPrefix rex.toBitVec) (hb : rexB rex.toBitVec = 0)
    (hx : rexX rex.toBitVec = 0) (dst : BitVec 3) (disp : BitVec 8)
    (addr : (40:Word)+disp.signExtend 64 = -num (8*j))
    (part : Slice p (rex :: 0x8b :: (AddrMode.base 5 (.d8 disp)).modrm dst ::
      (AddrMode.base 5 (.d8 disp)).tail)) :
    Changed r k root (p+4) (gprNumber 0 (rexR rex.toBitVec) dst) v ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  rw [←c.value]
  exact loadKeep o h rex hr dst (.base 5 (.d8 disp))
    ((by decide +kernel : ∀ d : BitVec 8, (AddrMode.base 5 (.d8 d)).Valid) disp) hx hb part
    (by change reg (stage r k) 5 + disp.signExtend 64 = _
        rw [bp,BitVec.add_assoc,addr,localAt,BitVec.sub_eq_add_neg]) c.writable.toBacked

private theorem hasWords (o : Ordinary r) (h : Reached r k root 0x203625)
    (rd : Backed (r.state k).cpu.external 0x20d008 8)
    (pos : 0 < wordCount (r.state k).cpu.external) :
    Reached r (k+2) root 0x203636 ∧ Still r k (k+2) ∧
    ∀ j, reg (stage r (k+2)) j = reg (stage r k) j := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have b := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x203630
    (cmp_m64_imm32_effect_step_data 0x203625 0x48 (by decide) (.rip 0x99d8) (by decide) rfl rfl 262144)
    (cmp_m64_imm32_effect_exact_data 0x203625 0x48 (by decide) (.rip 0x99d8) (by decide) rfl rfl 262144)
    ⟨h.pc,b.limit,b⟩ (by constructor; decide; decide; kernel_rfl) rfl rfl
  have a := Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
  have z : flags t = cmpSpec (memLoad (stage r k).external 0x20d008 64) 262144 := exactFlags e.flags
  have flag : cc (stage r (k+1)) 2 = false := by
    rw [cc,(Fetched.result step o).next o]
    change condHolds 2 (flags t) = _
    rw [z,Backed.load (n:=64) b,stage_ram,condHolds_2]
    change decide ((memLoad (r.state k).cpu.external 0x20d008 64).toNat < 262144) = false
    unfold wordCount at pos
    exact decide_eq_false (by omega)
  have c := cond32 o a.dest 2 0x10a _ flag (by constructor; decide; decide; kernel_rfl) (by decide)
  exact ⟨c.dest,a.still.trans c.still,fun j => (c.regs j).trans (a.regs j)⟩

structure AllocLocals (m : Ram) (sp : Word) (i : Slot) (src : Word) (off n d : Nat) (lim : Word) : Prop where
  normal : WrLocals m sp i src
  saved : WrStored m sp (num off) (num n) lim
  slot : Contains m (localAt sp 4) (wrSlot i (off+d))
  done : Contains m (localAt sp 6) (num d)

private theorem AllocLocals.above {P : Word → Prop}
    (s : AllocLocals (r.state k).cpu.external sp i src off n d v) (f : Flow r k l P)
    (h : Pipes.Above (r.state l).cpu.external (r.state k).cpu.external (sp-72)) :
    AllocLocals (r.state l).cpu.external sp i src off n d v := by
  have a := localLoc (d:=4) s.normal.space (by decide) (by decide)
  have b := localLoc (d:=6) s.normal.space (by decide) (by decide)
  have e : (sp-72).toNat+72 = sp.toNat := localLoc (d:=9) s.normal.space (by decide) (by decide)
  exact ⟨s.normal.above f h,s.saved.above s.normal.space h,s.slot.above (by omega) h,s.done.above (by omega) h⟩

private theorem AllocLocals.still
    (s : AllocLocals (r.state k).cpu.external sp i src off n d v) (f : Still r k l) :
    AllocLocals (r.state l).cpu.external sp i src off n d v :=
  s.above (P:=fun _ => False) (.plain f) (fun x _ hi => f.frame x hi)

structure ScanAt (r : KernelRun) (k : Nat) (root sp : Word) (i : Slot) (src : Word)
    (off n d : Nat) : Prop where
  pc : Reached r k root 0x203640
  locals : AllocLocals (r.state k).cpu.external sp i src off n d (reg (stage r k) 15)
  ptr : reg (stage r k) 4 = sp-72
  bp : reg (stage r k) 5 = sp+40
  start : reg (stage r k) 10 = num ((off+d)%4096)
  chunkSize : reg (stage r k) 13 = num (chunk (off+d) (n-d))
  limit : reg (stage r k) 15 = num (wordCount (r.state k).cpu.external)
  bx : reg (stage r k) 3 = 0
  index : reg (stage r k) 12 = 0

theorem block_alloc_enter (o : Ordinary r) (s : WrPrepared r k root sp i src off n d 0)
    (tables : LiveTables (r.state k).cpu.external) (pos : 0 < wordCount (r.state k).cpu.external) :
    ScanAt r (k+8) root sp i src off n d ∧ Flow r k (k+8) (StackPart sp) := by
  have pc : Reached r k root 0x203616 := s.pc
  obtain ⟨a,ra,fa,wa⟩ := stash o pc s.locals.space 4 (by decide) (by decide) 0x48 (by decide) rfl rfl
    2 0xb8 (by constructor; decide; decide; kernel_rfl)
    (by rw [s.bp,localAt,BitVec.add_assoc,BitVec.sub_eq_add_neg]; exact congrArg (sp + ·) (by decide))
  have one := s.locals.keep fa (by decide)
  obtain ⟨b,rb,fb,wb⟩ := stash o a one.space 6 (by decide) (by decide) 0x4c (by decide) rfl rfl
    4 0xa8 (by constructor; decide; decide; kernel_rfl)
    (by rw [ra,s.bp,localAt,BitVec.add_assoc,BitVec.sub_eq_add_neg]; exact congrArg (sp + ·) (by decide))
  have loc : AllocLocals (r.state (k+2)).cpu.external sp i src off n d (reg (stage r k) 15) := by
    refine ⟨one.keep fb (by decide),
      (s.stored.keep s.locals.space fa (by decide)).keep one.space fb (by decide),?_,?_⟩
    · rw [←s.slot]; exact keepLocal one.space fb wa (by decide)
    · rw [←s.done,←ra]; exact wb
  have f := (fa.allow (localFrame s.locals.space (by decide) (by decide))).trans
    (fb.allow (localFrame one.space (by decide) (by decide)))
  have c : Changed r (k+2) root 0x203625 2 noSpace :=
    Trap.mov64Imm32Step o b 0x48 0xc2 (by decide) rfl rfl 0xffffffe4 (by constructor; decide; decide; kernel_rfl)
  have pre := f.trans (.plain c.still)
  have rd : Backed (r.state (k+3)).cpu.external 0x20d008 8 :=
    (tables.flow pre).backed (by decide) (by decide)
  obtain ⟨d0,st,regs⟩ := hasWords o c.dest rd
    (by rw [wordCount,stackLoad pre _ _ (by decide)]; exact pos)
  have e : Changed r (k+5) root 0x203638 3 0 := xor32SelfStep o d0 0xdb rfl rfl (by constructor; decide; decide; kernel_rfl)
  have v : Changed r (k+6) root 0x20363b 12 0 :=
    xor32SelfRexStep o e.dest 0x45 0xe4 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have g := padWords o v.dest
  have tail := (((c.still.trans st).trans e.still).trans v.still).trans g.still
  have fl := f.trans (.plain tail)
  have keep (j : BitVec 5) (j2 : j ≠ 2) (j3 : j ≠ 3) (j12 : j ≠ 12) :
      reg (stage r (k+8)) j = reg (stage r k) j := by
    rw [g.regs,v.other j j12,e.other j j3,regs,c.other j j2,rb,ra]
  have r15 := keep 15 (by decide) (by decide) (by decide)
  refine ⟨⟨g.dest,by rw [r15]; exact loc.still tail,
    (keep 4 (by decide) (by decide) (by decide)).trans s.ptr,
    (keep 5 (by decide) (by decide) (by decide)).trans s.bp,
    (keep 10 (by decide) (by decide) (by decide)).trans s.start,
    (keep 13 (by decide) (by decide) (by decide)).trans s.chunkSize,?_,?_,?_⟩,fl⟩
  · rw [r15,s.limit,wordCount,wordCount,stackLoad fl _ _ (by decide)]
  · rw [g.regs,v.other 3 (by decide),e.val]
  · rw [g.regs,v.val]

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l u n d off j : Nat} {root sp p a w src v : Word} {i : Slot} {m m' : Ram}

structure AllocExit (r : KernelRun) (k : Nat) (root sp : Word) (i : Slot) (src : Word)
    (off n d : Nat) (v : Word) : Prop where
  pc : Reached r k root 0x203740
  locals : AllocLocals (r.state k).cpu.external sp i src off n d (reg (stage r k) 15)
  ptr : reg (stage r k) 4 = sp-72
  bp : reg (stage r k) 5 = sp+40
  start : reg (stage r k) 10 = num ((off+d)%4096)
  chunkSize : reg (stage r k) 13 = num (chunk (off+d) (n-d))
  limit : reg (stage r k) 15 = num (wordCount (r.state k).cpu.external)
  bx : reg (stage r k) 3 = num off
  count : reg (stage r k) 14 = num n
  dx : reg (stage r k) 2 = v

private theorem scanEmpty (o : Ordinary r) (s : ScanAt r k root sp i src off n d)
    (search : BitmapSearch r k l root (r.state k).cpu.external) (pc : Reached r l root 0x203715) :
    AllocExit r (l+4) root sp i src off n d noSpace ∧ Still r k (l+4) := by
  have loc := s.locals.still search.still
  have bp := (search.keep 5 (by decide)).trans s.bp
  have a : Changed r l root 0x203719 3 (num off) :=
    (loadLocal o pc bp loc.saved.offset 0x48 (by decide) rfl rfl 3 0xc0 (by decide) (by constructor; decide; decide; kernel_rfl)).1
  have b : Changed r (l+1) root 0x20371d 14 (num n) :=
    (loadLocal o a.dest ((a.other 5 (by decide)).trans bp) (loc.saved.count.move a.still.frame)
      0x4c (by decide) rfl rfl 6 0xc8 (by decide) (by constructor; decide; decide; kernel_rfl)).1
  have c : Changed r (l+2) root 0x203724 2 noSpace :=
    Trap.mov64Imm32Step o b.dest 0x48 0xc2 (by decide) rfl rfl 0xffffffe4 (by constructor; decide; decide; kernel_rfl)
  have e := jump8 o c.dest 0x1a (by constructor; decide; decide; kernel_rfl) (by decide)
  have st := (((search.still.trans a.still).trans b.still).trans c.still).trans e.still
  have keep (q : BitVec 5) (hq : q ∈ allocRegs) : reg (stage r (l+4)) q = reg (stage r k) q := by
    have ne := (by decide +kernel : ∀ q, q ∈ allocRegs → q ≠ 2 ∧ q ≠ 14 ∧ q ≠ 3) q hq
    rw [e.regs,c.other q ne.1,b.other q ne.2.1,a.other q ne.2.2,search.keep q hq]
  refine ⟨⟨e.dest,by rw [keep 15 (by decide)]; exact s.locals.still st,
    (keep 4 (by decide)).trans s.ptr,(keep 5 (by decide)).trans s.bp,
    (keep 10 (by decide)).trans s.start,(keep 13 (by decide)).trans s.chunkSize,?_,?_,?_,?_⟩,st⟩
  · rw [keep 15 (by decide),s.limit,wordCount,wordCount,stillMemLoadEq st _ _ (by decide)]
  · rw [e.regs,c.other 3 (by decide),b.other 3 (by decide),a.val]
  · rw [e.regs,c.other 14 (by decide),b.val]
  · rw [e.regs,c.val]

private theorem exitTest (o : Ordinary r) (s : AllocExit r k root sp i src off n d v) :
    Reached r (k+3) root (if v.msb then 0x203752 else 0x203749) ∧
    Still r k (k+3) ∧ reg (stage r (k+3)) 1 = wrSlot i (off+d) ∧
    ∀ j, j ≠ 1 → reg (stage r (k+3)) j = reg (stage r k) j := by
  obtain ⟨a,_,sf⟩ := test64SelfStep o s.pc 0x48 0xd2 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨b,flags⟩ := loadLocal o a.dest ((a.regs 5).trans s.bp) (s.locals.slot.move a.still.frame)
    0x48 (by decide) rfl rfl 1 0xb8 (by decide) (by constructor; decide; decide; kernel_rfl)
  change Changed r (k+1) root 0x203747 1 _ at b
  have flag : cc (stage r (k+2)) 8 = v.msb := by
    change cc _ 8 = (reg (stage r k) 2).msb at sf
    rw [cc,flags,←cc,sf,s.dx]
  have c := cond8 o b.dest 8 9 _ flag (by constructor; decide; decide; kernel_rfl) (by decide)
  refine ⟨?_,(a.still.trans b.still).trans c.still,(c.regs 1).trans b.val,?_⟩
  · cases h : v.msb <;> rw [h] at c <;> exact c.dest
  · intro j ne; rw [c.regs,b.other j ne,a.regs]

private theorem restoreIndex (o : Ordinary r) (pc : Reached r k root 0x203757)
    (loc : AllocLocals (r.state k).cpu.external sp i src off n d w)
    (bp : reg (stage r k) 5 = sp+40) (dx : reg (stage r k) 2 = v) :
    Reached r (k+4) root (if v.msb then 0x203768 else 0x203580) ∧
    Still r k (k+4) ∧ reg (stage r (k+4)) 2 = wrSlot i (off+d) ∧
    reg (stage r (k+4)) 12 = num d ∧
    ∀ j, j ≠ 2 → j ≠ 12 → reg (stage r (k+4)) j = reg (stage r k) j := by
  obtain ⟨a,_,sf⟩ := test64SelfStep o pc 0x48 0xd2 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨b,bf⟩ := loadLocal o a.dest ((a.regs 5).trans bp) (loc.done.move a.still.frame)
    0x4c (by decide) rfl rfl 4 0xa8 (by decide) (by constructor; decide; decide; kernel_rfl)
  change Changed r (k+1) root 0x20375e 12 _ at b
  obtain ⟨c,cf⟩ := loadLocal o b.dest (by rw [b.other 5 (by decide),a.regs,bp])
    (loc.slot.move (a.still.trans b.still).frame) 0x48 (by decide) rfl rfl 2 0xb8 (by decide) (by constructor; decide; decide; kernel_rfl)
  change Changed r (k+2) root 0x203762 2 _ at c
  have flag : cc (stage r (k+3)) 9 = !v.msb := by
    change cc _ 8 = (reg (stage r k) 2).msb at sf
    rw [cc,cf,bf,condHolds_9,←condHolds_8,←cc,sf,dx]
  have e := cond32 o c.dest 9 0xfffffe18 _ flag (by constructor; decide; decide; kernel_rfl) (by decide)
  refine ⟨?_,((a.still.trans b.still).trans c.still).trans e.still,(e.regs 2).trans c.val,
    by rw [e.regs,c.other 12 (by decide),b.val],?_⟩
  · cases h : v.msb <;> rw [h] at e <;> exact e.dest
  · intro j j2 j12; rw [e.regs,c.other j j2,b.other j j12,a.regs]

structure AllocationStopped (r : KernelRun) (k : Nat) (root sp : Word) (i : Slot) (off d : Nat) : Prop where
  pc : Reached r k root 0x203771
  ptr : reg (stage r k) 4 = sp-72
  size : Contains (r.state k).cpu.external (reg (stage r k) 5 + (0xb0#8).signExtend 64) (inodeAt i+8)
  bx : reg (stage r k) 3 = num off
  count : reg (stage r k) 12 = num d

theorem block_alloc_failure (o : Ordinary r) (s : AllocExit r k root sp i src off n d noSpace) :
    AllocationStopped r (k+11) root sp i off d ∧ Still r k (k+11) := by
  obtain ⟨pc,st,_,r1⟩ := exitTest o s
  have a : Changed r (k+3) root 0x203757 0 3 :=
    mov32Imm32Step o pc 0xb8 (by unfold MovImmOpcode; decide) 3 (by constructor; decide; decide; kernel_rfl)
  have pre := st.trans a.still
  obtain ⟨back,mid,_,count,r2⟩ := restoreIndex o a.dest (s.locals.still pre)
    (by rw [a.other 5 (by decide),r1 5 (by decide),s.bp])
    ((a.other 2 (by decide)).trans ((r1 2 (by decide)).trans s.dx))
  have b := jump32 o back 0xfffffe56 (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨c,z⟩ := test32SelfStep o b.dest 0xc0 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have flag : cc (stage r (k+10)) 5 = true := by
    change cc _ 4 = decide (lo (stage r (k+9)) 0 = 0) at z
    rw [cc,condHolds_5,←condHolds_4,←cc,z,lo,b.regs,r2 0 (by decide) (by decide),a.val]; rfl
  have e := cond32 o c.dest 5 0x1a6 _ flag (by constructor; decide; decide; kernel_rfl) (by decide)
  have all := (((pre.trans mid).trans b.still).trans c.still).trans e.still
  have keep (q : BitVec 5) (q0 : q ≠ 0) (q1 : q ≠ 1) (q2 : q ≠ 2) (q12 : q ≠ 12) :
      reg (stage r (k+11)) q = reg (stage r k) q := by
    rw [e.regs,c.regs,b.regs,r2 q q2 q12,a.other q q0,r1 q q1]
  refine ⟨⟨e.dest,(keep 4 (by decide) (by decide) (by decide) (by decide)).trans s.ptr,?_,
    (keep 3 (by decide) (by decide) (by decide) (by decide)).trans s.bx,
    by rw [e.regs,c.regs,b.regs,count]⟩,all⟩
  rw [keep 5 (by decide) (by decide) (by decide) (by decide),s.bp,
    show sp+40+(0xb0#8).signExtend 64 = localAt sp 5 by
      rw [localAt,BitVec.add_assoc,BitVec.sub_eq_add_neg]; exact congrArg (sp+·) (by decide)]
  exact s.locals.normal.size.move all.frame

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l b n d off j : Nat} {root sp p a w src v : Word} {i : Slot}

def slotMask (i : Slot) (pos : Nat) := RangeMask (wrSlot i pos) 4

private theorem wrSlotLoc (i : Slot) {pos : Nat} (lt : pos < 8388608) :
    (wrSlot i pos).toNat = (inodeAt i).toNat + (104+4*(pos/4096)) := by
  have := i.isLt; have := inodeAt_val i; exact Pipes.small_add (by omega)

theorem block_alloc_publish (o : Ordinary r) (s : AllocExit r k root sp i src off n d (num b))
    (fit : off+d < 8388608) (small : b < 16777216) (live : Resident (r.state k).cpu.external) :
    WrPrepared r (k+11) root sp i src off n d (b+1) ∧ Flow r k (k+11) (slotMask i (off+d)) := by
  have sign : (num b).msb = false := by
    rw [BitVec.msb_eq_toInt,BitVec.toInt,wordValue (by omega),decide_eq_false_iff_not]
    split <;> omega
  obtain ⟨pc,st,cx,r1⟩ := exitTest o s
  rw [sign] at pc
  have a : Changed r (k+3) root 0x20374c 0
      (((reg (stage r (k+3)) 2 + 1).setWidth 32).setWidth 64) :=
    lea32Step o pc 0 (.base 2 (.d8 1)) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have val : lo (stage r (k+4)) 0 = (num (b+1)).setWidth 32 := by
    rw [lo,a.val,lo_of_setWidth64,r1 2 (by decide),s.dx,←num_add]; rfl
  have pre := st.trans a.still
  have ib := i.isLt
  have loc := inodeAt_val i
  have addr := wrSlotLoc i fit
  obtain ⟨h,r2,_,f,after⟩ := stat_store32LowStep o a.dest 0 (.base 1 .none) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
    (a:=wrSlot i (off+d)) (P:=slotMask i (off+d))
    (by change reg (stage r (k+4)) 1 + 0 = _
        rw [a.other 1 (by decide),cx]; exact BitVec.add_zero _)
    ((live.flow (P:=fun _ => False) (.plain pre)).writable (by omega) (by omega)) (by omega)
    (by intro j hj
        have := Pipes.small_add (a:=wrSlot i (off+d)) (i:=j) (by omega)
        exact ⟨by omega,by omega⟩)
  have slot : blockNo (r.state (k+5)).cpu.external i ((off+d)/4096) = b+1 := by
    change (memLoad _ (wrSlot i (off+d)) 32).toNat = _
    rw [memLoad_after_store_self after (by omega) (by decide) (by decide)]
    change (lo (stage r (k+4)) 0).toNat = _
    rw [val,BitVec.toNat_setWidth,wordValue (by omega),Nat.mod_eq_of_lt (by omega)]
  have e : Changed r (k+5) root 0x203750 0 0 := xor32SelfStep o h 0xc0 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have g := jump8 o e.dest 5 (by constructor; decide; decide; kernel_rfl) (by decide)
  have mid := e.still.trans g.still
  have fl := ((Flow.plain pre).trans f).trans (.plain mid)
  have above : Pipes.Above (r.state (k+7)).cpu.external (r.state k).cpu.external (sp-72) := by
    intro x lo hi
    have bd : 0x1200000 ≤ (sp-72).toNat :=
      (localCell (d:=9) s.locals.normal.space (by decide) (by decide)).lo
    apply fl.frame x (.inl hi)
    intro bad; unfold slotMask RangeMask at bad; omega
  have loc7 := s.locals.above fl above
  have keep (q : BitVec 5) (q0 : q ≠ 0) (q1 : q ≠ 1) : reg (stage r (k+7)) q = reg (stage r k) q := by
    rw [g.regs,e.other q q0,r2,a.other q q0,r1 q q1]
  obtain ⟨dest,last,dx,count,r3⟩ := restoreIndex o g.dest loc7
    ((keep 5 (by decide) (by decide)).trans s.bp) ((keep 2 (by decide) (by decide)).trans s.dx)
  rw [sign] at dest
  have normal := loc7.still last
  have all := fl.trans (.plain last)
  have kept (q : BitVec 5) (q0 : q ≠ 0) (q1 : q ≠ 1) (q2 : q ≠ 2) (q12 : q ≠ 12) :
      reg (stage r (k+11)) q = reg (stage r k) q := (r3 q q2 q12).trans (keep q q0 q1)
  have lim := kept 15 (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨dest,normal.normal,by rw [lim]; exact normal.saved,
    (kept 4 (by decide) (by decide) (by decide) (by decide)).trans s.ptr,
    (kept 5 (by decide) (by decide) (by decide) (by decide)).trans s.bp,
    (kept 3 (by decide) (by decide) (by decide) (by decide)).trans s.bx,
    (kept 14 (by decide) (by decide) (by decide) (by decide)).trans s.count,count,?_,dx,
    (kept 10 (by decide) (by decide) (by decide) (by decide)).trans s.start,
    (kept 13 (by decide) (by decide) (by decide) (by decide)).trans s.chunkSize,?_⟩,all⟩
  · have eq : memLoad (r.state (k+11)).cpu.external 0x20d008 64 = memLoad (r.state k).cpu.external 0x20d008 64 := by
      apply flowMemLoadEq all _ _ (by decide)
      intro j hj bad
      have a : ((0x20d008:Word)+BitVec.ofNat 64 j).toNat = 0x20d008+j :=
        Pipes.small_add (by change 0x20d008+j < 0x1600000; omega)
      unfold slotMask RangeMask at bad; omega
    rw [lim,s.limit,wordCount,wordCount,eq]
  · change (memLoad _ (wrSlot i (off+d)) 32).toNat = _
    rw [stillMemLoadEq (mid.trans last) _ _ (by omega)]
    exact slot

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l u n d off j b : Nat} {root sp p a w src v : Word} {i : Slot} {m m' : Ram}

private theorem setBit (o : Ordinary r) (h : Reached r k root 0x2036c0) :
    Changed r k root 0x2036c3 9 (reg (stage r k) 9 ||| reg (stage r k) 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x2036c3
    (or_r64_r64_effect_step 0x2036c0 0x4d 0xc1 (by decide) rfl)
    (or_r64_r64_effect_exact 0x2036c0 0x4d 0xc1 (by decide) rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

def markMask (g : Nat) (x : Word) := RangeMask (groupAt g) 8 x ∨ RangeMask 0x4292e8 8 x

private theorem markBound {g : Nat} (lt : g < 262144) (x : Word) (h : markMask g x) :
    0x4292e8 ≤ x.toNat ∧ x.toNat < 0x629300 := by
  have loc := groupLoc g lt
  have hi : (0x4292e8:Word).toNat = 0x4292e8 := rfl
  unfold markMask RangeMask at h; omega

structure GroupUpdate (m m' : Ram) (g j : Nat) : Prop where
  cursor : hint m' = g
  bits : bitmapWord m' g = (1#64 <<< j) ||| bitmapWord m g

private theorem markGroup (o : Ordinary r) (hit : PickedBlock r k root m u j)
    (cur : hint m < wordCount m) (live : Resident (r.state k).cpu.external) :
    Reached r (k+3) root 0x2036d2 ∧ Flow r k (k+3) (markMask (scanGroup m u)) ∧
    GroupUpdate m (r.state (k+3)).cpu.external (scanGroup m u) j ∧
    ∀ q, q ≠ 9 → reg (stage r (k+3)) q = reg (stage r k) q := by
  let g := scanGroup m u
  have cap : wordCount m ≤ 262144 := Nat.min_le_right _ _
  have lt : g < 262144 := Nat.lt_of_lt_of_le (wrapBound cur hit.index).1 cap
  have loc := groupLoc g lt
  have a := setBit o hit.pc
  have first : Flow r k (k+1) (markMask g) := .plain a.still
  obtain ⟨b,rb,fb,wb⟩ := Dispatch.store64Step o a.dest 0x4c (by decide) 1 (.abs (some 6) 3 0x429300)
    (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl) (a:=groupAt g) (P:=RangeMask (groupAt g) 8)
    (by change (reg (stage r (k+1)) 6 <<< 3) + num 0x429300 = _
        rw [a.other 6 (by decide),hit.word,numShl _ _ (by unfold g at lt; omega),num_add,groupAt]
        exact congrArg num (by unfold g; omega))
    ((live.flow first).writable (by omega) (by omega)) (by omega)
    (by intro i hi; have := Pipes.small_add (a:=groupAt g) (i:=i) (by omega); exact ⟨by omega,by omega⟩)
  have val : bitmapWord (r.state (k+2)).cpu.external g = (1#64 <<< j) ||| bitmapWord m g := by
    rw [bitmapWord,memLoad_after_store_self wb (by omega) (by decide) (by decide)]
    change reg (stage r (k+1)) 9 = _
    rw [a.val,hit.mask,hit.bits]
  have front := first.trans (fb.allow fun _ h => .inl h)
  have base : (0x4292e8:Word).toNat = 0x4292e8 := rfl
  obtain ⟨c,rc,fc,wc⟩ := Dispatch.store64Step o b 0x48 (by decide) 6 (.rip 0x225c16)
    (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl) (a:=0x4292e8) (P:=RangeMask 0x4292e8 8)
    (by rfl) ((live.flow front).writable (by decide) (by decide)) (by decide)
    (by intro i hi; have := Pipes.small_add (a:=0x4292e8) (i:=i) (by omega); exact ⟨by omega,by omega⟩)
  refine ⟨c,front.trans (fc.allow fun _ h => .inr h),⟨?_,?_⟩,?_⟩
  · rw [hint,memLoad_after_store_self wc (by decide) (by decide) (by decide)]
    change (reg (stage r (k+2)) 6).toNat = _
    rw [rb,a.other 6 (by decide),hit.word,wordValue (by unfold g at lt; omega)]
  · refine (flowMemLoadEq fc (groupAt g) 64 (by omega) ?_).trans val
    intro i hi bad; have := Pipes.small_add (a:=groupAt g) (i:=i) (by omega)
    unfold RangeMask at bad; omega
  · intro q ne; rw [rc,rb,a.other q ne]

def chosen (m : Ram) (u j : Nat) := scanGroup m u * 64 + j + 1

theorem block_alloc_mark (o : Ordinary r) (hit : PickedBlock r k root m u j)
    (cur : hint m < wordCount m) (live : Resident (r.state k).cpu.external) :
    Reached r (k+10) root 0x2036e9 ∧ Flow r k (k+10) (markMask (scanGroup m u)) ∧
    GroupUpdate m (r.state (k+10)).cpu.external (scanGroup m u) j ∧
    reg (stage r (k+10)) 14 = num (chosen m u j - 1) ∧
    reg (stage r (k+10)) 7 = blockAddr m (chosen m u j) 0 ∧
    reg (stage r (k+10)) 15 = reg (stage r k) 13 ∧ reg (stage r (k+10)) 13 = reg (stage r k) 10 ∧
    reg (stage r (k+10)) 4 = reg (stage r k) 4 ∧ reg (stage r (k+10)) 5 = reg (stage r k) 5 := by
  obtain ⟨pc,flow,update,regs⟩ := markGroup o hit cur live
  have a := hintShift o pc
  have b : Changed r (k+4) root 0x2036d9 14 (reg (stage r (k+4)) 14 + reg (stage r (k+4)) 3) :=
    add64 o a.dest 0x49 0xde (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have c := wrapShift o b.dest
  obtain ⟨d,_⟩ := sub64RR o c.dest 0x49 0xd6 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have e : Changed r (k+7) root 0x2036e3 14 (reg (stage r (k+7)) 14 + reg (stage r (k+7)) 1) :=
    add64 o d.dest 0x49 0xce (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have f : Changed r (k+8) root 0x2036e6 15 (reg (stage r (k+8)) 13) :=
    mov64RRStep o e.dest 0x4d 0xef (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have g : Changed r (k+9) root 0x2036e9 13 (reg (stage r (k+9)) 10) :=
    mov64RRStep o f.dest 0x4d 0xd5 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have st := (((((a.still.trans b.still).trans c.still).trans d.still).trans e.still).trans f.still).trans g.still
  have keep (q : BitVec 5) (q2 : q ≠ 2) (q9 : q ≠ 9) (q14 : q ≠ 14) :
      reg (stage r (k+8)) q = reg (stage r k) q := by
    rw [e.other q q14,d.other q q14,c.other q q2,b.other q q14,a.other q q14,regs q q9]
  have last (q : BitVec 5) (q2 : q ≠ 2) (q9 : q ≠ 9) (q13 : q ≠ 13) (q14 : q ≠ 14) (q15 : q ≠ 15) :
      reg (stage r (k+10)) q = reg (stage r k) q := by
    rw [g.other q q13,f.other q q15,keep q q2 q9 q14]
  have cap : wordCount m ≤ 262144 := Nat.min_le_right _ _
  have lt := hit.index
  obtain ⟨small,bd⟩ := wrapBound cur lt
  have loc := groupLoc (scanGroup m u) (by omega)
  refine ⟨g.dest,flow.trans (.plain st),⟨?_,?_⟩,?_,
    (last 7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hit.addr,?_,?_,
    last 4 (by decide) (by decide) (by decide) (by decide) (by decide),
    last 5 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · rw [hint,stillMemLoadEq st _ _ (by decide)]; exact update.cursor
  · rw [bitmapWord,stillMemLoadEq st _ _ (by omega)]; exact update.bits
  · have sub : reg (stage r (k+7)) 14 = reg (stage r (k+6)) 14 - reg (stage r (k+6)) 2 := d.val
    rw [g.other 14 (by decide),f.other 14 (by decide),e.val,sub,c.other 14 (by decide),b.val,a.val,
      a.other 3 (by decide),regs 14 (by decide),regs 3 (by decide),hit.start,hit.mul,
      c.val,b.other 2 (by decide),a.other 2 (by decide),regs 2 (by decide),hit.offset,
      d.other 1 (by decide),c.other 1 (by decide),b.other 1 (by decide),a.other 1 (by decide),
      regs 1 (by decide),hit.bit,numShl _ _ (by omega),numShl _ _ (by omega),num_add,
      numSub (by omega) (by omega),num_add]
    unfold chosen scanGroup; exact congrArg num (by omega)
  · rw [g.other 15 (by decide),f.val,keep 13 (by decide) (by decide) (by decide)]
  · rw [g.val,f.other 10 (by decide),keep 10 (by decide) (by decide) (by decide)]

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k : Nat} {root sp dst : Word}
private theorem zeroCall (o : Ordinary r) (h : Reached r k root 0x2036e9)
    (ptr : reg (stage r k) 4 = sp) (room : Space (r.state k).cpu.external sp 2)
    (map : Direct.Mapped r k root) (area : HighClear (r.state k).cpu.external dst 4096)
    (aligned : dst.toNat%4096 = 0) (di : reg (stage r k) 7 = dst) :
    ∃ t, Reached r t root 0x2036ee ∧
      Flow r k t (fun x => StackPart sp x ∨ RangeMask dst 4096 x) ∧
      (∀ j, j ∈ 13 :: wrRegs → reg (stage r t) j = reg (stage r k) j) ∧
      ∀ j < 4096, (r.state t).cpu.external[dst+num j]? = some 0 := by
  have pushed : Pushed r k root 0x206f40 (sp-8) 0x2036ee :=
    call o h (by rw [ptr]) room.fst 0x3852 (by constructor; decide; decide; kernel_rfl) (by decide)
  have bd := sub8Bound room.fst
  have top := room.fst.hi
  have topSp : sp.toNat ≤ 0x1600000 := by
    have e : (sp-8+8).toNat = (sp-8).toNat+8 := by
      rw [BitVec.toNat_add,show (8:Word).toNat=8 from rfl,Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.sub_add_cancel] at e; omega
  have front := Flow.push pushed bd
  have ent : Entering r (k+1) root 0x206f40 0x2036ee 1 :=
    ⟨pushed.dest,.start (by rw [pushed.ptr]; exact room.rest.move (fun _ x => pushed.keep x))
      (by rw [pushed.ptr]; exact ⟨pushed.keep pushed.entry,pushed.top⟩),by decide⟩
  have mp := front.mapped map (by
    intro x hit hx
    have lo : 0x1a00000 ≤ x.toNat := hit.1
    have := hx.2; omega)
  obtain ⟨l,done,bytes⟩ := kzero_page o ent mp (area.flow front) aligned
    (by rw [pushed.regs 7 (by decide),di])
  refine ⟨l,done.dest,(front.allow fun _ hx => .inl hx).trans (done.flow.allow ?_),?_,bytes⟩
  · intro x hx
    rw [pushed.ptr] at hx
    exact hx.imp_left fun h => ⟨h.1,by have := h.2; omega⟩
  · intro j hj
    by_cases j4 : j = 4
    · rw [j4,done.rsp,pushed.ptr,BitVec.sub_add_cancel,ptr]
    have cj : callee j := by
      simp only [wrRegs,List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [callee_saved_mem] <;> decide
    rw [done.callee j cj j4,pushed.regs j j4]

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l u n d off j b : Nat} {root sp p a w src v : Word} {i : Slot} {m m' : Ram}

private theorem afterZero (o : Ordinary r) (pc : Reached r k root 0x2036ee)
    (loc : AllocLocals (r.state k).cpu.external sp i src off n d (num (wordCount (r.state k).cpu.external)))
    (ptr : reg (stage r k) 4 = sp-72) (bp : reg (stage r k) 5 = sp+40)
    (chunkSize : reg (stage r k) 15 = num (chunk (off+d) (n-d)))
    (start : reg (stage r k) 13 = num ((off+d)%4096))
    (val : reg (stage r k) 14 = v) :
    AllocExit r (k+11) root sp i src off n d v ∧ Still r k (k+11) := by
  have a : Changed r k root 0x2036f1 10 (reg (stage r k) 13) :=
    mov64RRStep o pc 0x4d 0xea (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have b : Changed r (k+1) root 0x2036f4 13 (reg (stage r (k+1)) 15) :=
    mov64RRStep o a.dest 0x4d 0xfd (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have c : Changed r (k+2) root 0x2036f8 15 (num (wordCount (r.state k).cpu.external)) :=
    (loadLocal o b.dest (by rw [b.other 5 (by decide),a.other 5 (by decide),bp])
      (loc.saved.maxWords.move (a.still.trans b.still).frame)
      0x4c (by decide) rfl rfl 7 0x98 (by decide) (by constructor; decide; decide; kernel_rfl)).1
  have e : Changed r (k+3) root 0x2036fd 1 1 :=
    mov32Imm32Step o c.dest 0xb9 (by unfold MovImmOpcode; decide) 1 (by constructor; decide; decide; kernel_rfl)
  have f : Changed r (k+4) root 0x203700 0 (reg (stage r (k+4)) 14) :=
    mov64RRStep o e.dest 0x4c 0xf0 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨g,z⟩ := testCl o f.dest (by constructor; decide; decide; kernel_rfl)
  have flag : cc (stage r (k+6)) 5 = true := by
    rw [cc,condHolds_5,←condHolds_4,←cc,z,f.other 1 (by decide),e.val]; rfl
  have h := cond8 o g.dest 5 0x21 _ flag (by constructor; decide; decide; kernel_rfl) (by decide)
  have u : Changed r (k+7) root 0x203729 2 (reg (stage r (k+7)) 0) :=
    mov64RRStep o h.dest 0x48 0xc2 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have pre := ((((((a.still.trans b.still).trans c.still).trans e.still).trans f.still).trans
    g.still).trans h.still).trans u.still
  have mid (q : BitVec 5) (q0 : q ≠ 0) (q1 : q ≠ 1) (q2 : q ≠ 2) :
      reg (stage r (k+8)) q = reg (stage r (k+3)) q := by
    rw [u.other q q2,h.regs,g.regs,f.other q q0,e.other q q1]
  have keep (q : BitVec 5) (q0 : q ≠ 0) (q1 : q ≠ 1) (q2 : q ≠ 2)
      (q10 : q ≠ 10) (q13 : q ≠ 13) (q15 : q ≠ 15) : reg (stage r (k+8)) q = reg (stage r k) q := by
    rw [mid q q0 q1 q2,c.other q q15,b.other q q13,a.other q q10]
  have bp8 := (keep 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans bp
  have x : Changed r (k+8) root 0x20372d 3 (num off) :=
    (loadLocal o u.dest bp8 (loc.saved.offset.move pre.frame) 0x48 (by decide) rfl rfl 3 0xc0 (by decide) (by constructor; decide; decide; kernel_rfl)).1
  have y : Changed r (k+9) root 0x203731 14 (num n) :=
    (loadLocal o x.dest ((x.other 5 (by decide)).trans bp8) (loc.saved.count.move (pre.trans x.still).frame)
      0x4c (by decide) rfl rfl 6 0xc8 (by decide) (by constructor; decide; decide; kernel_rfl)).1
  have last := padPicked o y.dest
  have st := ((pre.trans x.still).trans y.still).trans last.still
  have saved (q : BitVec 5) (q3 : q ≠ 3) (q14 : q ≠ 14) :
      reg (stage r (k+11)) q = reg (stage r (k+8)) q := by rw [last.regs,y.other q q14,x.other q q3]
  have lim : reg (stage r (k+11)) 15 = num (wordCount (r.state k).cpu.external) := by
    rw [saved 15 (by decide) (by decide),mid 15 (by decide) (by decide) (by decide),c.val]
  refine ⟨⟨last.dest,by rw [lim]; exact loc.still st,?_,(saved 5 (by decide) (by decide)).trans bp8,
    ?_,?_,?_,?_,?_,?_⟩,st⟩
  · rw [saved 4 (by decide) (by decide),keep 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),ptr]
  · rw [saved 10 (by decide) (by decide),mid 10 (by decide) (by decide) (by decide),
      c.other 10 (by decide),b.other 10 (by decide),a.val,start]
  · rw [saved 13 (by decide) (by decide),mid 13 (by decide) (by decide) (by decide),
      c.other 13 (by decide),b.val,a.other 15 (by decide),chunkSize]
  · rw [lim,wordCount,wordCount,stillMemLoadEq st _ _ (by decide)]
  · rw [last.regs,y.other 3 (by decide),x.val]
  · rw [last.regs,y.val]
  · rw [saved 2 (by decide) (by decide),u.val,h.regs,g.regs,f.val,e.other 14 (by decide),
      c.other 14 (by decide),b.other 14 (by decide),a.other 14 (by decide),val]

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t u n d off j b : Nat} {root sp p a w src v : Word} {i : Slot} {m m' : Ram}

def pageMask (m : Ram) (b : Nat) := RangeMask (blockAddr m b 0) 4096
def reserveMask (sp : Word) (m : Ram) (b : Nat) (x : Word) :=
  markMask ((b-1)/64) x ∨ StackPart (sp-72) x ∨ pageMask m b x

structure Reserved (r : KernelRun) (k l : Nat) (sp : Word) (b : Nat) : Prop where
  nz : b ≠ 0
  cap : b ≤ capacity (r.state k).cpu.external
  free : ¬ marked (r.state k).cpu.external b
  flow : Flow r k l (reserveMask sp (r.state k).cpu.external b)
  update : GroupUpdate (r.state k).cpu.external (r.state l).cpu.external ((b-1)/64) ((b-1)%64)
  zero : ∀ j < 4096, (r.state l).cpu.external[blockAddr (r.state k).cpu.external b j]? = some 0

private theorem poolPage (pages : ReadPool m) (nz : b ≠ 0) (cap : b ≤ capacity m) :
    HighClear m (blockAddr m b 0) 4096 :=
  pages.area (sz:=0) nz cap (by decide) (by decide)

private theorem scanSuccess (o : Ordinary r) (s : ScanAt r k root sp i src off n d)
    (search : BitmapSearch r k l root (r.state k).cpu.external)
    (hit : PickedBlock r l root (r.state k).cpu.external u j)
    (cur : hint (r.state k).cpu.external < wordCount (r.state k).cpu.external)
    (live : Resident (r.state k).cpu.external) (pages : ReadPool (r.state k).cpu.external)
    (aligned : (pool (r.state k).cpu.external).toNat%4096 = 0)
    (map : Direct.Mapped r k root) (room : Space (r.state k).cpu.external (sp-72) 2) :
    let b := chosen (r.state k).cpu.external u j
    ∃ t, AllocExit r t root sp i src off n d (num (b-1)) ∧ Reserved r k t sp b := by
  let m := (r.state k).cpu.external
  let b := chosen m u j
  let g := scanGroup m u
  have lt := hit.lt
  have counts : wordCount m ≤ 262144 := Nat.min_le_right _ _
  have small : g < 262144 := Nat.lt_of_lt_of_le (wrapBound cur hit.index).1 counts
  have loc := groupLoc g small
  have ix : (b-1)/64 = g := by unfold b chosen g; omega
  have mod : (b-1)%64 = j := by unfold b chosen; omega
  obtain ⟨nz,cap,free⟩ := hit.available cur
  have area : HighClear m (blockAddr m b 0) 4096 := poolPage pages nz cap
  have align : (blockAddr m b 0).toNat%4096 = 0 := by
    unfold blockAddr
    have h : (pool m).toNat%4096 = 0 := aligned
    rw [BitVec.toNat_add,num,BitVec.toNat_ofNat]; omega
  obtain ⟨pc,fl,update,number,addr,amount,start,ptr,bp⟩ :=
    block_alloc_mark o hit cur (live.flow (P:=fun _ => False) (.plain search.still))
  have pre := (Flow.plain search.still).trans fl
  have mp := pre.mapped map (by
    intro x tab bad
    have lo : 0x1a00000 ≤ x.toNat := tab.1
    have := (markBound small x bad).2; omega)
  have ptr' := ptr.trans ((search.keep 4 (by decide)).trans s.ptr)
  obtain ⟨t,dest,zf,regs,bytes⟩ := zeroCall o pc ptr' (flowSpace pre room) mp (area.flow pre) align addr
  have f := pre.join zf
  have stackLo : 0x1200000 ≤ (sp-72).toNat :=
    (localCell (d:=9) s.locals.normal.space (by decide) (by decide)).lo
  have above : Pipes.Above (r.state t).cpu.external (r.state k).cpu.external (sp-72) := by
    intro x lo hi
    apply f.frame _ (.inl hi)
    rintro (mark|stack|page)
    · have := (markBound small x mark).2; omega
    · have := stack.2; omega
    · have := area.lo; have := page.1; omega
  have wc : wordCount (r.state t).cpu.external = wordCount m := by
    have eq : memLoad (r.state t).cpu.external 0x20d008 64 = memLoad m 0x20d008 64 := by
      apply flowMemLoadEq f _ _ (by decide)
      intro q hq bad
      have a : ((0x20d008:Word)+BitVec.ofNat 64 q).toNat = 0x20d008+q :=
        Pipes.small_add (by change 0x20d008+q < 0x1600000; omega)
      rcases bad with mark|stack|page
      · have := (markBound small _ mark).1; omega
      · have := stack.1; omega
      · have := area.lo; have := page.1; omega
    rw [wordCount,wordCount,eq]
  have locs := s.locals.above f above
  rw [s.limit,←show wordCount (r.state t).cpu.external = wordCount (r.state k).cpu.external from wc] at locs
  obtain ⟨exit,tail⟩ := afterZero o dest locs ((regs 4 (by decide)).trans ptr')
    ((regs 5 (by decide)).trans (bp.trans ((search.keep 5 (by decide)).trans s.bp)))
    ((regs 15 (by decide)).trans (amount.trans ((search.keep 13 (by decide)).trans s.chunkSize)))
    ((regs 13 (by decide)).trans (start.trans ((search.keep 10 (by decide)).trans s.start)))
    ((regs 14 (by decide)).trans number)
  have same (x : Word) (low : x.toNat+8 ≤ 0x1200000) :
      memLoad (r.state (t+11)).cpu.external x 64 = memLoad (r.state (l+10)).cpu.external x 64 := by
    apply flowMemLoadEq (zf.trans (.plain tail)) _ _ (by omega)
    intro q hq bad
    have := Pipes.small_add (a:=x) (i:=q) (by omega)
    rcases bad with stack|page
    · have := stack.1; omega
    · have := area.lo; have := page.1; omega
  change ∃ t, AllocExit r t root sp i src off n d (num (b-1)) ∧ Reserved r k t sp b
  refine ⟨t+11,exit,nz,cap,free,?_,?_,?_⟩
  · unfold reserveMask; rw [ix]; exact f.trans (.plain tail)
  · rw [ix,mod]
    constructor
    · rw [hint,same _ (by decide)]; exact update.cursor
    · rw [bitmapWord,same _ (by omega)]; exact update.bits
  · intro q hq
    have z := bytes q hq
    rw [blockPlus,Nat.zero_add] at z
    exact (tail.high.ram _ (.inr (pages.pages b nz cap q hq).1)).trans z

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t u n d off j b pos : Nat} {root sp p a w src v : Word} {i : Slot} {m m' : Ram}

def allocationMask (sp : Word) (m : Ram) (i : Slot) (pos b : Nat) (x : Word) :=
  StackPart sp x ∨ markMask ((b-1)/64) x ∨ slotMask i pos x ∨ pageMask m b x

structure Allocation (r : KernelRun) (k l : Nat) (sp : Word) (i : Slot) (pos b : Nat) : Prop where
  nz : b ≠ 0
  cap : b ≤ capacity (r.state k).cpu.external
  free : ¬ marked (r.state k).cpu.external b
  flow : Flow r k l (allocationMask sp (r.state k).cpu.external i pos b)
  update : GroupUpdate (r.state k).cpu.external (r.state l).cpu.external ((b-1)/64) ((b-1)%64)
  zero : ∀ j < 4096, (r.state l).cpu.external[blockAddr (r.state k).cpu.external b j]? = some 0

private theorem Reserved.finish (a : Reserved r k l sp b)
    (pre : Flow r u k (StackPart sp)) (post : Flow r l t (slotMask i pos))
    (lt : pos < 8388608) (room : Space (r.state u).cpu.external sp 9)
    (pages : ReadPool (r.state u).cpu.external) :
    Allocation r u t sp i pos b := by
  let m := (r.state u).cpu.external
  have layout : pool (r.state k).cpu.external = pool m := stackLoad pre _ _ (by decide)
  have cap : b ≤ capacity m := by
    have h := a.cap
    rw [capacity,wordCount,stackLoad pre _ _ (by decide)] at h; exact h
  have count : b ≤ 16777216 := by unfold capacity wordCount at cap; omega
  have nz := a.nz
  have bd : (b-1)/64 < 262144 := by omega
  have group := groupLoc _ bd
  have idx := wrSlotLoc i lt
  have ib := i.isLt
  have il := inodeAt_val i
  have cur : (0x4292e8:Word).toNat = 0x4292e8 := rfl
  have eq : bitmapWord (r.state k).cpu.external ((b-1)/64) = bitmapWord m ((b-1)/64) :=
    stackLoad pre _ _ (by omega)
  have aft (x : Word) (lo : 0x4292e8 ≤ x.toNat) (hi : x.toNat+8 ≤ 0x1600000) :
      memLoad (r.state t).cpu.external x 64 = memLoad (r.state l).cpu.external x 64 := by
    apply flowMemLoadEq post _ _ hi
    intro j hj bad
    have := Pipes.small_add (a:=x) (i:=j) (by omega)
    unfold slotMask RangeMask at bad; omega
  refine ⟨nz,cap,?_,?_,⟨?_,?_⟩,?_⟩
  · intro bad; apply a.free
    change (bitmapWord (r.state k).cpu.external ((b-1)/64)).getLsbD ((b-1)%64) = true
    rw [eq]; exact bad
  · refine ((pre.allow fun _ h => .inl h).trans (a.flow.allow ?_)).trans
      (post.allow fun _ h => .inr (.inr (.inl h)))
    rintro x (mark|stack|page)
    · exact .inr (.inl mark)
    · have loc : (sp-72).toNat+72 = sp.toNat := localLoc (d:=9) room (by decide) (by decide)
      exact .inl ⟨stack.1,by have := stack.2; omega⟩
    · unfold pageMask blockAddr at page
      rw [layout] at page; exact .inr (.inr (.inr page))
  · rw [hint,aft _ (by decide) (by decide)]; exact a.update.cursor
  · rw [bitmapWord,aft _ (by omega) (by omega)]
    exact a.update.bits.trans (congrArg ((1#64 <<< ((b-1)%64)) ||| ·) eq)
  · intro j hj
    have high := (pages.pages b nz cap j hj).1
    have atByte := a.zero j hj
    rw [blockAddr,layout] at atByte
    refine (post.frame _ (.inr (.inr high)) ?_).trans atByte
    intro bad; unfold slotMask RangeMask at bad; omega

private theorem stackHint (f : Flow r k l (StackPart sp)) :
    hint (r.state l).cpu.external = hint (r.state k).cpu.external :=
  congrArg BitVec.toNat (stackLoad f 0x4292e8 64 (by decide))

private theorem stackCount (f : Flow r k l (StackPart sp)) :
    wordCount (r.state l).cpu.external = wordCount (r.state k).cpu.external := by
  rw [wordCount,wordCount,stackLoad f _ _ (by decide)]

private theorem stackExhausted (f : Flow r k l (StackPart sp))
    (full : Exhausted (r.state l).cpu.external) : Exhausted (r.state k).cpu.external := by
  intro b nz cap
  have ok : b ≤ capacity (r.state l).cpu.external := by rw [capacity,stackCount f]; exact cap
  have h := full b nz ok
  unfold capacity wordCount at cap
  have loc := groupLoc ((b-1)/64) (by omega)
  change (num _).toNat = _ at loc
  rw [marked,stackLoad f _ _ (by omega)] at h; exact h

theorem block_alloc (o : Ordinary r) (s : WrPrepared r k root sp i src off n d 0)
    (live : Resident (r.state k).cpu.external) (tables : LiveTables (r.state k).cpu.external)
    (pages : ReadPool (r.state k).cpu.external)
    (aligned : (pool (r.state k).cpu.external).toNat%4096 = 0)
    (cur : hint (r.state k).cpu.external < wordCount (r.state k).cpu.external)
    (map : Direct.Mapped r k root) (room : Space (r.state k).cpu.external (sp-72) 2)
    (fit : off+d < 8388608) :
    ∃ t, (AllocationStopped r t root sp i off d ∧ Flow r k t (StackPart sp) ∧
          Exhausted (r.state k).cpu.external) ∨
      ∃ b, WrPrepared r t root sp i src off n d b ∧ Allocation r k t sp i (off+d) b := by
  obtain ⟨start,front⟩ := block_alloc_enter o s tables (by omega)
  have live' := live.flow front
  have pages' := payloadPages front (sp:=sp) (fun _ => Or.inl) pages
  have cur' : hint (r.state (k+8)).cpu.external < wordCount (r.state (k+8)).cpu.external := by
    rw [stackHint front,stackCount front]; exact cur
  obtain ⟨l,search⟩ := block_alloc_search o start.pc live' pages'.boot cur' start.bx start.index start.limit
  rcases search.result with ⟨pc,full⟩|⟨u,j,hit⟩
  · obtain ⟨exit,st⟩ := scanEmpty o start search pc
    obtain ⟨stop,tail⟩ := block_alloc_failure o exit
    exact ⟨_,.inl ⟨stop,front.trans (.plain (st.trans tail)),stackExhausted front full⟩⟩
  · have top := (localCell (d:=1) s.locals.space (by decide) (by decide)).hi
    have loc1 := localLoc (d:=1) s.locals.space (by decide) (by decide)
    have mp := front.mapped map (by
      intro x hit bad
      have lo : 0x1a00000 ≤ x.toNat := hit.1
      have := bad.2; omega)
    have align : (pool (r.state (k+8)).cpu.external).toNat%4096 = 0 := by
      rw [pool,stackLoad front _ _ (by decide)]; exact aligned
    obtain ⟨t,exit,res⟩ := scanSuccess o start search hit cur' live' pages' align mp (flowSpace front room)
    have small := res.cap
    unfold capacity wordCount at small
    have nz := res.nz
    obtain ⟨done,post⟩ := block_alloc_publish o exit fit (by omega) (live'.flow res.flow)
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr nz)] at done
    exact ⟨_,.inr ⟨_,done,res.finish front post fit s.locals.space pages⟩⟩

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t u n d off j b pos g : Nat} {root sp p a w src v : Word}
  {i q : Slot} {m m' m₁ m₂ : Ram}

structure SameIndex (m m' : Ram) : Prop where
  base : pool m' = pool m
  count : wordCount m' = wordCount m
  cursor : hint m' = hint m
  slot : ∀ i j, j < 2048 → blockNo m' i j = blockNo m i j
  bit : ∀ b, b ≠ 0 → b ≤ capacity m → (marked m' b ↔ marked m b)

private theorem SameIndex.byLoad
    (same : ∀ (x : Word) (n : Nat), x.toNat + n/8 ≤ 0x1200000 →
      (x.toNat + n/8 ≤ 0x222ae0 ∨ 0x4292e8 ≤ x.toNat ∨
        n = 32 ∧ ∃ i : Slot, ∃ j < 2048, x = inodeAt i + num (104+4*j)) →
      memLoad m' x n = memLoad m x n) : SameIndex m m' := by
  refine ⟨same _ _ (by decide) (.inl (by decide)),?_,?_,?_,?_⟩
  · rw [wordCount,wordCount,same _ _ (by decide) (.inl (by decide))]
  · rw [hint,hint,same _ _ (by decide) (.inr (.inl (by decide)))]
  · intro q j hj
    have ib := q.isLt
    have loc := inodeAt_val q
    have eq : (inodeAt q+num (104+4*j)).toNat = (inodeAt q).toNat+(104+4*j) :=
      Pipes.small_add (by omega)
    exact congrArg BitVec.toNat (same _ _ (by omega) (.inr (.inr ⟨rfl,q,j,hj,rfl⟩)))
  · intro b nz cap
    unfold capacity wordCount at cap
    have loc := wordValue (n:=0x429300+8*((b-1)/64)) (by omega)
    rw [marked,marked,same _ _ (by omega) (.inr (.inl (by omega)))]

private theorem SameIndex.ofFlow {P : Word → Prop} (fl : Flow r k l P)
    (away : ∀ x, P x → StackPart sp x ∨ 2^32 ≤ x.toNat) :
    SameIndex (r.state k).cpu.external (r.state l).cpu.external :=
  .byLoad (fun a n hi _ => payloadLoad fl away a n hi)

private theorem SameIndex.capacityEq (s : SameIndex m m') : capacity m' = capacity m := by
  rw [capacity,capacity,s.count]

private theorem SameIndex.transport (s : SameIndex m m') (a : owns m i j b) : owns m' i j b :=
  ⟨a.1,a.2.1,(s.slot _ _ a.1).trans a.2.2⟩

private theorem SameIndex.back (s : SameIndex m m') (a : owns m' i j b) : owns m i j b :=
  ⟨a.1,a.2.1,(s.slot _ _ a.1).symm.trans a.2.2⟩

structure IndexStep (m m' : Ram) (i : Slot) (pos b : Nat) : Prop where
  base : pool m' = pool m
  count : wordCount m' = wordCount m
  cursor : hint m' < wordCount m'
  valid : b ≤ capacity m
  nz : b ≠ 0
  install : blockNo m' i (pos/4096) = b
  source : blockNo m i (pos/4096) = b ∨ (blockNo m i (pos/4096) = 0 ∧ ¬ marked m b)
  other : ∀ q j, j < 2048 → q ≠ i ∨ j ≠ pos/4096 → blockNo m' q j = blockNo m q j
  bit : ∀ c, c ≠ 0 → c ≤ capacity m → (marked m' c ↔ marked m c ∨ c = b)

private theorem IndexStep.extend (s : IndexStep m₁ m₂ i pos b) (a : SameIndex m m₁) (z : SameIndex m₂ m')
    (lt : pos < 8388608) : IndexStep m m' i pos b := by
  have valid := s.valid
  rw [a.capacityEq] at valid
  refine ⟨z.base.trans (s.base.trans a.base),z.count.trans (s.count.trans a.count),
    by rw [z.cursor,z.count]; exact s.cursor,valid,s.nz,(z.slot i _ (by omega)).trans s.install,?_,?_,?_⟩
  · have h := s.source; rw [a.slot _ _ (by omega),a.bit b s.nz valid] at h; exact h
  · intro q j hj ne; rw [z.slot _ _ hj,s.other _ _ hj ne,a.slot _ _ hj]
  · intro c nz cap
    have ok : c ≤ capacity m₁ := by rw [a.capacityEq]; exact cap
    rw [z.bit c nz (by rw [capacity,s.count]; exact ok),s.bit c nz ok,a.bit c nz cap]

private theorem IndexStep.hold (s : IndexStep m m' i pos b)
    {c : Nat} (h : owns m q j c) : owns m' q j c := by
  by_cases away : q ≠ i ∨ j ≠ pos/4096
  · exact ⟨h.1,h.2.1,(s.other q j h.1 away).trans h.2.2⟩
  have eq : q = i := Classical.byContradiction fun ne => away (.inl ne)
  have p : j = pos/4096 := Classical.byContradiction fun ne => away (.inr ne)
  subst q; subst j
  rcases s.source with known|fresh
  · exact ⟨h.1,h.2.1,s.install.trans (known.symm.trans h.2.2)⟩
  · exact False.elim (h.2.1 (h.2.2.symm.trans fresh.1))

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t u n d off j b pos g : Nat} {root sp p a w src v : Word}
  {i q : Slot} {m m' m₁ m₂ : Ram}

def wrFoot (sp : Word) (i : Slot) (x : Word) :=
  StackPart sp x ∨
  ((inodeAt i).toNat+104 ≤ x.toNat ∧ x.toNat < (inodeAt i).toNat+8296) ∨
  (0x4292e8 ≤ x.toNat ∧ x.toNat < 0x629300) ∨ 2^32 ≤ x.toNat

private theorem wrFoot.small (i : Slot) (x : Word) (h : wrFoot sp i x) : WriteKernelMask sp x := by
  have := i.isLt; have := inodeAt_val i
  rcases h with stack|slot|map|hi
  · exact .inl stack
  · exact .inr (.inl ⟨by omega,by omega⟩)
  · exact .inr (.inl ⟨by omega,by omega⟩)
  · exact .inr (.inr hi)

private theorem wrFoot.load {P : Word → Prop} (f : Flow r k l P)
    (sub : ∀ x, P x → wrFoot sp i x) (a : Word) (n : Nat) (low : a.toNat+n/8 ≤ 0x1200000)
    (away : a.toNat+n/8 ≤ (inodeAt i).toNat+104 ∨ (inodeAt i).toNat+8296 ≤ a.toNat)
    (below : a.toNat+n/8 ≤ 0x4292e8 ∨ 0x629300 ≤ a.toNat) :
    memLoad (r.state l).cpu.external a n = memLoad (r.state k).cpu.external a n := by
  apply flowMemLoadEq f _ _ (by omega)
  intro j hj bad
  have := Pipes.small_add (a:=a) (i:=j) (by omega)
  have h := sub _ bad
  unfold wrFoot StackPart at h; omega

private theorem wrBase (f : Flow r k l (wrFoot sp i)) :
    pool (r.state l).cpu.external = pool (r.state k).cpu.external := by
  have := inodeAt_val i
  exact wrFoot.load f (fun _ h => h) _ _ (by decide) (.inl (by change 0x20d000+8 ≤ _; omega)) (.inl (by decide))

private theorem wrWords (f : Flow r k l (wrFoot sp i)) :
    wordCount (r.state l).cpu.external = wordCount (r.state k).cpu.external := by
  have := inodeAt_val i
  rw [wordCount,wordCount,wrFoot.load f (fun _ h => h) _ _ (by decide)
    (.inl (by change 0x20d008+8 ≤ _; omega)) (.inl (by decide))]

private theorem wrPool (f : Flow r k l (wrFoot sp i)) (pages : ReadPool (r.state k).cpu.external) :
    ReadPool (r.state l).cpu.external := by
  refine ⟨⟨pages.boot.lo,pages.boot.hi,fun j hj => f.live _ (.inl ?_) (pages.boot.live j hj)⟩,?_⟩
  · rw [Pipes.small_add (by change 0x20d000+j < 0x1600000; omega)]
    change 0x20d000+j < 0x1600000; omega
  · intro b nz ok j hj
    rw [capacity,wrWords f] at ok
    have h := pages.pages b nz ok j hj
    rw [blockAddr,wrBase f]
    exact ⟨h.1,h.2.1,f.live _ (.inr (.inr h.1)) h.2.2⟩

private theorem Allocation.foot (a : Allocation r k l sp i pos b)
    (pages : ReadPool (r.state k).cpu.external) (lt : pos < 8388608) :
    Flow r k l (wrFoot sp i) := by
  have hi := (pages.pages _ a.nz a.cap 0 (by decide)).1
  have cap := a.cap; unfold capacity wordCount at cap
  have loc := wrSlotLoc i lt
  apply a.flow.allow
  rintro x (stack|mark|slot|page)
  · exact .inl stack
  · exact .inr (.inr (.inl (markBound (by omega) _ mark)))
  · unfold slotMask RangeMask at slot; exact .inr (.inl ⟨by omega,by omega⟩)
  · exact .inr (.inr (.inr (Nat.le_trans hi page.1)))

private theorem oneBit {j t : Nat} (lt : t < 64) :
    (1#64 <<< j).getLsbD t = decide (t = j) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases eq : t = j
  · subst j; simp [lt]
  · have diff : t < j ∨ (0 < t-j ∧ t-j < 64) := by omega
    rcases diff with h|h
    · simp [eq,h]
    · have zero : (1#64).getLsbD (t-j) = false :=
        (by decide +kernel : ∀ q : Fin 64, 0 < q.val → (1#64).getLsbD q.val = false) ⟨_,h.2⟩ h.1
      rw [zero]; simp [eq]

private theorem Allocation.indexStep (a : Allocation r k l sp i pos b)
    (pages : ReadPool (r.state k).cpu.external) (lt : pos < 8388608)
    (empty : blockNo (r.state k).cpu.external i (pos/4096) = 0)
    (new : blockNo (r.state l).cpu.external i (pos/4096) = b) :
    IndexStep (r.state k).cpu.external (r.state l).cpu.external i pos b := by
  have foot := a.foot pages lt
  have cap := a.cap; have nz := a.nz
  have small : b ≤ 16777216 := by unfold capacity wordCount at cap; omega
  have hi := (pages.pages _ a.nz a.cap 0 (by decide)).1
  have ib := i.isLt; have loc := inodeAt_val i
  have slot := wrSlotLoc i lt
  have grp := groupLoc ((b-1)/64) (by omega)
  have cursor : (0x4292e8:Word).toNat = 0x4292e8 := rfl
  refine ⟨wrBase foot,wrWords foot,?_,cap,nz,new,.inr ⟨empty,a.free⟩,?_,?_⟩
  · rw [a.update.cursor,wrWords foot]
    unfold capacity at cap; omega
  · intro q j hj ne
    have qb := q.isLt; have lq := inodeAt_val q
    have addr : (inodeAt q+num (104+4*j)).toNat = (inodeAt q).toNat+(104+4*j) := Pipes.small_add (by omega)
    apply congrArg BitVec.toNat
    apply flowMemLoadEq a.flow _ _ (by omega)
    intro z hz bad
    have := Pipes.small_add (a:=inodeAt q+num (104+4*j)) (i:=z) (by omega)
    have diff : q.val ≠ i.val ∨ j ≠ pos/4096 := ne.imp_left (fun ne eq => ne (Fin.ext eq))
    rcases bad with stack|mark|installed|page
    · have := stack.1; omega
    · have := (markBound (by omega) _ mark).1; omega
    · unfold slotMask RangeMask at installed; omega
    · have := page.1; omega
  · intro c cnz bound
    unfold capacity wordCount at bound
    have addr := groupLoc ((c-1)/64) (by omega)
    change (bitmapWord _ ((c-1)/64)).getLsbD ((c-1)%64) = true ↔
      (bitmapWord _ ((c-1)/64)).getLsbD ((c-1)%64) = true ∨ c = b
    by_cases eq : (c-1)/64 = (b-1)/64
    · rw [eq,a.update.bits,BitVec.getLsbD_or,oneBit (by omega),Bool.or_eq_true,decide_eq_true_eq]
      exact ⟨fun h => h.elim (fun same => .inr (by omega)) Or.inl,
        fun h => h.elim Or.inr (fun same => .inl (by rw [same]))⟩
    · have same : bitmapWord (r.state l).cpu.external ((c-1)/64) =
          bitmapWord (r.state k).cpu.external ((c-1)/64) := by
        apply flowMemLoadEq a.flow _ _ (by omega)
        intro z hz bad
        have := Pipes.small_add (a:=groupAt ((c-1)/64)) (i:=z) (by omega)
        rcases bad with stack|(word|hint)|installed|page
        · have := stack.1; omega
        · unfold RangeMask at word; omega
        · unfold RangeMask at hint; omega
        · unfold slotMask RangeMask at installed; omega
        · have := page.1; omega
      rw [same]
      exact ⟨Or.inl,fun h => h.elim id (fun bad => False.elim (eq (by rw [bad])))⟩

end Ramfs

namespace Ramfs
variable {u n d off j b pos g t c : Nat} {i q : Slot} {m m' m₀ m₁ m₂ : Ram}

private theorem SameIndex.trans (a : SameIndex m m₁) (z : SameIndex m₁ m₂) : SameIndex m m₂ :=
  ⟨z.base.trans a.base,z.count.trans a.count,z.cursor.trans a.cursor,
   fun q j h => (z.slot q j h).trans (a.slot q j h),
   fun b nz ok => (z.bit b nz (by rw [a.capacityEq]; exact ok)).trans (a.bit b nz ok)⟩

structure Ledger (m m' : Ram) (i : Slot) (off d : Nat) : Prop where
  base : pool m' = pool m
  count : wordCount m' = wordCount m
  cursor : hint m' < wordCount m'
  keep : ∀ {q j b}, owns m q j b → owns m' q j b
  changes : ∀ {q j b}, owns m' q j b → owns m q j b ∨
    (q = i ∧ blockNo m q j = 0 ∧ touches off d j ∧ b ≤ capacity m ∧ ¬ marked m b)
  unique : ∀ {q j q' j' b}, owns m' q j b → owns m' q' j' b → q = q' ∧ j = j'
  bits : ∀ b, b ≠ 0 → b ≤ capacity m →
    (marked m' b ↔ marked m b ∨ ∃ j, fresh m m' i j b)
  empty : d = 0 → SameIndex m m'

private theorem Ledger.start (s : SameIndex m m') (inv : RamfsInvariants m) :
    Ledger m m' i off 0 := by
  refine ⟨s.base,s.count,by rw [s.cursor,s.count]; exact inv.cursor,fun h => s.transport h,
    fun h => .inl (s.back h),fun a b => inv.unique (s.back a) (s.back b),?_,fun _ => s⟩
  intro b nz ok; rw [s.bit b nz ok]
  refine ⟨Or.inl,fun h => h.elim id ?_⟩
  rintro ⟨j,h,empty⟩; exact inv.used (s.back h)

private theorem Ledger.info (a : Ledger m m₁ i off d) (inv : RamfsInvariants m)
    (h : owns m₁ q j b) : b ≤ capacity m ∧ marked m₁ b := by
  rcases a.changes h with old|⟨rfl,empty,_,cap,_⟩
  · have cap := (inv.valid old).2.2.2
    exact ⟨cap,(a.bits b h.2.1 cap).mpr (.inl (inv.used old))⟩
  · exact ⟨cap,(a.bits b h.2.1 cap).mpr (.inr ⟨j,h,empty⟩)⟩

private theorem IndexStep.either (s : IndexStep m m' i pos b) (h : owns m' q j c) :
    owns m q j c ∨ (q = i ∧ j = pos/4096 ∧ c = b ∧ blockNo m i (pos/4096) = 0 ∧ ¬ marked m b) := by
  by_cases away : q ≠ i ∨ j ≠ pos/4096
  · exact .inl ⟨h.1,h.2.1,(s.other q j h.1 away).symm.trans h.2.2⟩
  have same : q = i := Classical.byContradiction fun ne => away (.inl ne)
  have page : j = pos/4096 := Classical.byContradiction fun ne => away (.inr ne)
  subst q; subst j
  have eq := h.2.2.symm.trans s.install
  rcases s.source with old|new
  · exact .inl ⟨h.1,h.2.1,old.trans eq.symm⟩
  · exact .inr ⟨rfl,rfl,eq,new⟩

private theorem Ledger.extend (a : Ledger m m₁ i off d) (inv : RamfsInvariants m)
    (s : IndexStep m₁ m₂ i (off+d) b) (limit : off+d < 8388608) (pos : 0 < t) :
    Ledger m m₂ i off (d+t) := by
  have cap : capacity m₁ = capacity m := by rw [capacity,capacity,a.count]
  have good := s.valid; rw [cap] at good
  have fresh0 (empty : blockNo m₁ i ((off+d)/4096) = 0) : blockNo m i ((off+d)/4096) = 0 := by
    apply Classical.byContradiction
    intro nz
    have h : owns m i ((off+d)/4096) (blockNo m i ((off+d)/4096)) := ⟨by omega,nz,rfl⟩
    exact (a.keep h).2.1 ((a.keep h).2.2.symm.trans empty)
  refine ⟨s.base.trans a.base,s.count.trans a.count,s.cursor,fun h => s.hold (a.keep h),?_,?_,?_,by intro; omega⟩
  · intro q j c h
    rcases s.either h with prev|⟨rfl,rfl,rfl,empty,free⟩
    · rcases a.changes prev with old|⟨eq,z,hit,bound,unused⟩
      · exact .inl old
      · exact .inr ⟨eq,z,by unfold touches at hit ⊢; omega,bound,unused⟩
    · exact .inr ⟨rfl,fresh0 empty,by unfold touches; omega,good,
        fun use => free ((a.bits _ s.nz good).mpr (.inl use))⟩
  · intro q j q' j' c h h'
    rcases s.either h with prev|⟨eq,idx,bc,_,free⟩ <;>
      rcases s.either h' with prev'|⟨eq',idx',bc',_,free'⟩
    · exact a.unique prev prev'
    · exact False.elim (free' (bc' ▸ (a.info inv prev).2))
    · exact False.elim (free (bc ▸ (a.info inv prev').2))
    · exact ⟨eq.trans eq'.symm,idx.trans idx'.symm⟩
  · intro c nz valid
    rw [s.bit c nz (by rw [cap]; exact valid),a.bits c nz valid]
    constructor
    · rintro ((old|⟨j,h,z⟩)|eq)
      · exact .inl old
      · exact .inr ⟨j,s.hold h,z⟩
      · subst c
        rcases s.source with old|⟨new,_⟩
        · have own : owns m₁ i ((off+d)/4096) b := ⟨by omega,s.nz,old⟩
          exact (a.bits b nz valid).mp (a.info inv own).2 |>.imp_right
            (fun ⟨j,h,z⟩ => ⟨j,s.hold h,z⟩)
        · exact .inr ⟨_,⟨by omega,s.nz,s.install⟩,fresh0 new⟩
    · rintro (old|⟨j,h,z⟩)
      · exact .inl (.inl old)
      · rcases s.either h with prev|⟨_,_,eq,_⟩
        · exact .inl (.inr ⟨j,prev,z⟩)
        · exact .inr eq

private theorem Ledger.same (a : Ledger m m₁ i off d) (z : SameIndex m₁ m₂) :
    Ledger m m₂ i off d := by
  refine ⟨z.base.trans a.base,z.count.trans a.count,by rw [z.cursor,z.count]; exact a.cursor,
    fun h => z.transport (a.keep h),fun h => a.changes (z.back h),
    fun h h' => a.unique (z.back h) (z.back h'),?_,fun e => (a.empty e).trans z⟩
  intro b nz ok; rw [z.bit b nz (by rw [capacity,a.count]; exact ok),a.bits b nz ok]
  exact ⟨fun h => h.imp_right (fun ⟨j,p,e⟩ => ⟨j,z.transport p,e⟩),
    fun h => h.imp_right (fun ⟨j,p,e⟩ => ⟨j,z.back p,e⟩)⟩

end Ramfs

namespace Ramfs
variable {u n d off j b pos g t c z : Nat} {i q : Slot} {m m' m₀ m₁ m₂ : Ram}

variable {io : KernelBuffer}

structure ChunkEffect (io : KernelBuffer) (m m₁ m₂ : Ram) (i : Slot) (off d t b : Nat) : Prop where
  update : IndexStep m₁ m₂ i (off+d) b
  fit : off+d+t ≤ 8388608
  pos : 0 < t
  room : (off+d)%4096 + t ≤ 4096
  written : ∀ j < t, m₂[blockAddr m b ((off+d)%4096+j)]? = m[io.byte (d+j)]?
  elsewhere : ∀ c, c ≠ 0 → c ≤ capacity m → ∀ z < 4096,
    c ≠ b ∨ z < (off+d)%4096 ∨ (off+d)%4096+t ≤ z →
    m₂[blockAddr m c z]? =
      if c = b ∧ blockNo m₁ i ((off+d)/4096) = 0 then some 0 else m₁[blockAddr m c z]?

structure ByteTrace (io : KernelBuffer) (m m' : Ram) (i : Slot) (off d : Nat) : Prop extends Ledger m m' i off d where
  data : ∀ j < d, ∃ b, owns m' i ((off+j)/4096) b ∧
    m'[blockAddr m b ((off+j)%4096)]? = m[io.byte j]?
  cleared : ∀ {j b}, fresh m m' i j b → ∀ z < 4096, (j*4096+z < off ∨ off+d ≤ j*4096+z) →
    m'[blockAddr m b z]? = some 0
  gap : gapZeros m m' i off
  unchanged : ∀ c, c ≠ 0 → c ≤ capacity m → ∀ z < 4096, ¬ overwritten m m' i off d c z →
    m'[blockAddr m c z]? = m[blockAddr m c z]?

private theorem ByteTrace.same (a : ByteTrace io m m₁ i off d) (z : SameIndex m₁ m₂)
    (pages : ReadPool m) (inv : RamfsInvariants m)
    (eq : ∀ x : Word, 2^32 ≤ x.toNat → m₂[x]? = m₁[x]?) :
    ByteTrace io m m₂ i off d := by
  have high {b j t : Nat} (h : owns m₁ i j b) (ht : t < 4096) :=
    (pages.pages b h.2.1 (a.toLedger.info inv h).1 t ht).1
  refine ⟨a.toLedger.same z,?_,?_,?_,?_⟩
  · intro j hj
    obtain ⟨b,h,byte⟩ := a.data j hj
    exact ⟨b,z.transport h,(eq _ (high h (by omega))).trans byte⟩
  · intro j b f t ht away
    have h := z.back f.1
    exact (eq _ (high h ht)).trans (a.cleared ⟨h,f.2⟩ t ht away)
  · intro x hx; exact (eq x hx.1).trans (a.gap x hx)
  · intro c nz ok t ht away
    refine (eq _ (pages.pages c nz ok t ht).1).trans (a.unchanged c nz ok t ht ?_)
    rintro ⟨j,h,e⟩; exact away ⟨j,z.transport h,e⟩

private theorem ByteTrace.extend (a : ByteTrace io m m₁ i off d) (inv : RamfsInvariants m)
    (s : ChunkEffect io m m₁ m₂ i off d t b) :
    ByteTrace io m m₂ i off (d+t) := by
  have fit := s.fit
  have len := s.pos
  have room := s.room
  have step := s.update
  have log := a.toLedger.extend inv step (by omega) len
  have own : owns m₂ i ((off+d)/4096) b := ⟨by omega,step.nz,step.install⟩
  have saved {j c z : Nat} (h : owns m₁ i j c) (hz : z < 4096)
      (away : j*4096+z < off+d ∨ off+(d+t) ≤ j*4096+z) :
      m₂[blockAddr m c z]? = m₁[blockAddr m c z]? := by
    have info := a.toLedger.info inv h
    have clear : ¬ (c = b ∧ blockNo m₁ i ((off+d)/4096) = 0) := by
      rintro ⟨rfl,zero⟩
      rcases step.source with used|new
      · exact step.nz (used.symm.trans zero)
      · exact new.2 info.2
    refine (s.elsewhere c h.2.1 info.1 z hz ?_).trans (ite_eq_right clear)
    by_cases same : c = b
    · subst c
      have eq := (log.unique (step.hold h) own).2; omega
    · exact .inl same
  refine ⟨log,?_,?_,?_,?_⟩
  · intro j hj
    by_cases old : j < d
    · obtain ⟨c,h,byte⟩ := a.data j old
      exact ⟨c,step.hold h,(saved h (by omega) (.inl (by omega))).trans byte⟩
    · have page : (off+j)/4096 = (off+d)/4096 := by omega
      refine ⟨b,by rw [page]; exact own,?_⟩
      have byte := s.written (j-d) (by omega)
      rw [Nat.add_sub_of_le (by omega : d ≤ j),show (off+d)%4096+(j-d) = (off+j)%4096 by omega] at byte
      exact byte
  · intro j c f z hz away
    rcases step.either f.1 with old|⟨_,rfl,rfl,empty,_⟩
    · exact (saved old hz (by omega)).trans (a.cleared ⟨old,f.2⟩ z hz (by omega))
    · have ok := step.valid; rw [capacity,a.count] at ok
      rw [s.elsewhere _ step.nz ok _ hz (by omega),ite_eq_left ⟨rfl,empty⟩]
  · intro x hx
    obtain ⟨high,gt,unaligned,nz,j,hj,rfl⟩ := hx
    have old : owns m i (fileSize m i/4096) (blockNo m i (fileSize m i/4096)) := ⟨by omega,nz,rfl⟩
    have eq := saved (a.keep old) (z:=fileSize m i%4096+j) (by omega) (.inl (by omega))
    exact eq.trans (a.gap _ ⟨high,gt,unaligned,nz,j,hj,rfl⟩)
  · intro c nz cap z hz away
    have prior : ¬ overwritten m m₁ i off d c z := by
      rintro ⟨j,p,w⟩
      apply away
      exact ⟨j,step.hold p,by omega⟩
    have diff : c ≠ b ∨ z < (off+d)%4096 ∨ (off+d)%4096+t ≤ z := by
      by_cases same : c = b
      · subst c
        have ne : ¬ (off ≤ (off+d)/4096*4096+z ∧ (off+d)/4096*4096+z < off+(d+t)) :=
          fun hit => away ⟨_,own,.inr (.inr hit)⟩
        omega
      · exact .inl same
    have noNew : ¬ (c = b ∧ blockNo m₁ i ((off+d)/4096) = 0) := by
      rintro ⟨rfl,empty⟩
      have zero : blockNo m i ((off+d)/4096) = 0 := by
        apply Classical.byContradiction
        intro ne
        have old := a.keep (q:=i) (j:=(off+d)/4096) ⟨by omega,ne,rfl⟩
        exact ne (old.2.2.symm.trans empty)
      exact away ⟨_,own,.inl zero⟩
    rw [s.elsewhere _ nz cap _ hz diff,ite_eq_right noNew]
    exact a.unchanged _ nz cap _ hz prior

end Ramfs

namespace Ramfs
variable {io : KernelBuffer}
variable {r : KernelRun} {k l t u n d off j b pos g : Nat} {root sp p a w src v : Word}
  {i q : Slot} {m m' m₁ m₂ : Ram}

private theorem ByteTrace.start (inv : RamfsInvariants (r.state k).cpu.external)
    (pages : ReadPool (r.state k).cpu.external) (top : sp.toNat ≤ 0x1600000)
    (lt : off < 8388608)
    (fl : Flow r k l (fun x => StackPart sp x ∨ gapBytes (r.state k).cpu.external i off x))
    (zero : gapZeros (r.state k).cpu.external (r.state l).cpu.external i off) :
    ByteTrace io (r.state k).cpu.external (r.state l).cpu.external i off 0 := by
  have same := SameIndex.ofFlow fl (sp:=sp) (fun _ h => h.imp_right fun h => h.1)
  refine ⟨Ledger.start same inv,by intro j hj; omega,?_,zero,?_⟩
  · intro j b h
    have prev := same.back h.1
    exact False.elim (prev.2.1 (prev.2.2.symm.trans h.2))
  · intro c nz ok z hz clear
    have high := (pages.pages c nz ok z hz).1
    apply fl.frame _ (.inr (.inr high))
    rintro (stack|⟨_,gt,_,yes,j,hj,eq⟩)
    · have := stack.2; omega
    · let sz := fileSize (r.state k).cpu.external i
      have p : owns (r.state k).cpu.external i (sz/4096)
          (blockNo (r.state k).cpu.external i (sz/4096)) := ⟨by unfold sz; omega,yes,rfl⟩
      obtain ⟨beq,idx⟩ := blockInject nz yes ok (inv.valid p).2.2.2 hz (t':=sz%4096+j)
        (by unfold sz; omega) eq
      apply clear
      refine ⟨sz/4096,same.transport ⟨p.1,nz,beq.symm⟩,.inr (.inl ?_)⟩
      unfold sz at idx ⊢; omega

private theorem sizeIndex (fl : Flow r k l (fun x => d ≠ 0 ∧ sizeMask i x)) :
    SameIndex (r.state k).cpu.external (r.state l).cpu.external := by
  have ib := i.isLt
  have loc := inodeAt_val i
  have sz := Pipes.small_add (a:=inodeAt i) (i:=8) (by omega)
  change (inodeAt i+8).toNat = _ at sz
  apply SameIndex.byLoad
  intro x n low away
  apply flowMemLoadEq fl _ _ (by omega)
  intro j hj bad
  have := Pipes.small_add (a:=x) (i:=j) (by omega)
  unfold sizeMask RangeMask at bad
  rcases away with h|h|⟨rfl,q,t,ht,rfl⟩
  · omega
  · omega
  · have qb := q.isLt
    have ql := inodeAt_val q
    have eq : (inodeAt q+num (104+4*t)).toNat = (inodeAt q).toNat+(104+4*t) :=
      Pipes.small_add (by omega)
    omega

private theorem wrSize (fl : Flow r k l (wrFoot sp i)) (q : Slot) :
    fileSize (r.state l).cpu.external q = fileSize (r.state k).cpu.external q := by
  have := i.isLt; have := inodeAt_val i
  have := q.isLt; have := inodeAt_val q
  have v := Pipes.small_add (a:=inodeAt q) (i:=8) (by omega)
  change (inodeAt q+8).toNat = _ at v
  exact congrArg BitVec.toNat (wrFoot.load fl (fun _ h => h) _ _ (by omega) (by omega) (by omega))

private theorem ByteTrace.finish (a : ByteTrace io (r.state k).cpu.external (r.state t).cpu.external i off d)
    (fl : Flow r k l (wrFoot sp i)) (tail : Flow r l t (fun x => d ≠ 0 ∧ sizeMask i x))
    (live : generation (r.state k).cpu.external i ≠ 0) (nz : i.val ≠ 0)
    (pos : 0 < d) (limit : off+d ≤ 8388608)
    (sz : fileSize (r.state t).cpu.external i = max (fileSize (r.state k).cpu.external i) (off+d))
    (inv : RamfsInvariants (r.state k).cpu.external) (pages : ReadPool (r.state k).cpu.external) :
    WritePages (r.state k).cpu.external (r.state t).cpu.external i io.byte off d := by
  have il := inodeAt_val i
  have ib := i.isLt
  have iv : (inodeAt i+8).toNat = (inodeAt i).toNat+8 := Pipes.small_add (a:=inodeAt i) (i:=8) (by omega)
  have same (x : Word) (n : Nat) (low : x.toNat+n/8 ≤ 0x1200000)
      (away : x.toNat+n/8 ≤ (inodeAt i).toNat+8 ∨ (inodeAt i).toNat+16 ≤ x.toNat) :
      memLoad (r.state t).cpu.external x n = memLoad (r.state l).cpu.external x n := by
    apply flowMemLoadEq tail _ _ (by omega)
    intro j hj bad
    have := Pipes.small_add (a:=x) (i:=j) (by omega)
    unfold sizeMask RangeMask at bad; omega
  have tables : WriteTables (r.state k).cpu.external (r.state t).cpu.external i off d := by
    refine ⟨live,nz,pos,limit,a.base,a.count,a.cursor,?_,?_,sz,?_,fun h => (a.keep h).2.2,
      ?_,?_,fun h h' => (a.unique h.1 h'.1).2,a.bits⟩
    · intro q
      have := q.isLt; have := inodeAt_val q
      exact (same _ _ (by omega) (by omega)).trans
        (wrFoot.load fl (fun _ h => h) _ _ (by omega) (by omega) (by omega))
    · intro q
      have := q.isLt; have := inodeAt_val q
      have v : (inodeAt q+24).toNat = (inodeAt q).toNat+24 := Pipes.small_add (a:=inodeAt q) (i:=24) (by omega)
      exact (same _ _ (by omega) (by omega)).trans
        (wrFoot.load fl (fun _ h => h) _ _ (by omega) (by omega) (by omega))
    · intro q ne
      have := q.isLt; have := inodeAt_val q
      have diff : q.val ≠ i.val := fun eq => ne (Fin.ext eq)
      have v : (inodeAt q+8).toNat = (inodeAt q).toNat+8 := Pipes.small_add (a:=inodeAt q) (i:=8) (by omega)
      exact (congrArg BitVec.toNat (same _ _ (by omega) (by omega))).trans (wrSize fl q)
    · intro j hit
      unfold touches at hit
      obtain ⟨b,h,_⟩ := a.data (j*4096-off) (by omega)
      rw [show (off+(j*4096-off))/4096 = j by omega] at h
      rw [h.2.2]; exact h.2.1
    · intro q j hj diff
      have old : blockNo (r.state k).cpu.external q j = 0 := by
        apply Classical.byContradiction
        intro ne; exact diff (a.keep (q:=q) (j:=j) ⟨hj,ne,rfl⟩).2.2
      have new : blockNo (r.state t).cpu.external q j ≠ 0 := by rw [←old]; exact diff
      rcases a.changes (q:=q) (j:=j) ⟨hj,new,rfl⟩ with prior|⟨eq,_,hit,cap,free⟩
      · exact False.elim (diff prior.2.2.symm)
      · exact ⟨eq,hit,old,cap,free⟩
  refine ⟨tables,?_,?_,?_,?_⟩
  · apply payloadOfBytes
    intro j hj
    obtain ⟨b,h,byte⟩ := a.data j hj
    rw [physicalAt,h.2.2,blockAddr,a.base]; exact byte
  · intro j b f z hz away
    rw [physical,blockAddr,a.base]
    exact congrArg (fun x : Option UInt8 => x.getD 0) (a.cleared f z hz away)
  · intro size b gap unaligned yes j hj
    have old : owns (r.state k).cpu.external i (size/4096) b := ⟨by omega,yes,rfl⟩
    have high := (pages.pages b yes (inv.valid old).2.2.2 (size%4096+j) (by omega)).1
    rw [physical,blockAddr,a.base]
    exact congrArg (fun x : Option UInt8 => x.getD 0) (a.gap _ ⟨high,gap,unaligned,yes,j,hj,rfl⟩)
  · intro c yes cap t ht away
    rw [physical,blockAddr,a.base]
    exact congrArg (fun x : Option UInt8 => x.getD 0) (a.unchanged _ yes cap _ ht away)

end Ramfs

namespace Ramfs
variable {io : KernelBuffer}
variable {r : KernelRun} {k l t u n d off j b pos g c : Nat} {root sp p a w src v : Word}
  {i q : Slot} {m m' m₁ m₂ : Ram}

structure WritablePage (io : KernelBuffer) (r : KernelRun) (k l : Nat) (root sp : Word) (i : Slot) (off n d b : Nat) : Prop where
  copy : WrPrepared r l root sp i io.base off n d b
  step : IndexStep (r.state k).cpu.external (r.state l).cpu.external i (off+d) b
  flow : Flow r k l (wrFoot sp i)
  initial : ∀ c, c ≠ 0 → c ≤ capacity (r.state k).cpu.external → ∀ z < 4096,
    (r.state l).cpu.external[blockAddr (r.state k).cpu.external c z]? =
      if c = b ∧ blockNo (r.state k).cpu.external i ((off+d)/4096) = 0 then some 0
      else (r.state k).cpu.external[blockAddr (r.state k).cpu.external c z]?

private theorem getWritable (o : Ordinary r) (p : WrPrepared r k root sp i io.base off n d b)
    (live : Resident (r.state k).cpu.external) (tables : LiveTables (r.state k).cpu.external)
    (pages : ReadPool (r.state k).cpu.external)
    (aligned : (pool (r.state k).cpu.external).toNat%4096 = 0)
    (log : Ledger m (r.state k).cpu.external i off d) (inv : RamfsInvariants m)
    (map : Direct.Mapped r k root) (room : Space (r.state k).cpu.external (sp-72) 2)
    (fit : off+d < 8388608) (top : sp.toNat ≤ 0x1600000) :
    ∃ l, (AllocationStopped r l root sp i off d ∧ Flow r k l (StackPart sp) ∧
      Exhausted (r.state k).cpu.external) ∨ ∃ c, WritablePage io r k l root sp i off n d c := by
  by_cases empty : b = 0
  · subst b
    obtain ⟨t,stop|⟨b,s,a⟩⟩ := block_alloc o p live tables pages aligned log.cursor map room fit
    · exact ⟨t,.inl stop⟩
    refine ⟨t,.inr ⟨b,s,a.indexStep pages fit p.block s.block,a.foot pages fit,?_⟩⟩
    intro c nz ok z hz
    by_cases same : c = b
    · subst c; rw [ite_eq_left ⟨rfl,p.block⟩]; exact a.zero _ hz
    rw [ite_eq_right (fun h => same h.1)]
    have hi := (pages.pages c nz ok z hz).1
    apply a.flow.frame _ (.inr (.inr hi))
    rintro (stack|mark|slot|page)
    · have := stack.2; omega
    · have cap := a.cap; unfold capacity wordCount at cap
      have := (markBound (by omega) _ mark).2; omega
    · have := inodeAt_val i; have := i.isLt; have := wrSlotLoc i fit
      unfold slotMask RangeMask at slot; omega
    · obtain ⟨j,hj,eq⟩ := ((poolPage pages a.nz a.cap).range _).mp page
      rw [blockPlus,Nat.zero_add] at eq
      exact same (blockInject nz a.nz ok a.cap hz hj eq).1
  · have old : owns (r.state k).cpu.external i ((off+d)/4096) b := ⟨by omega,empty,p.block⟩
    obtain ⟨cap,used⟩ := log.info inv old
    refine ⟨k,.inr ⟨b,p,⟨rfl,rfl,log.cursor,by rw [capacity,log.count]; exact cap,
      empty,p.block,.inl p.block,fun _ _ _ _ => rfl,?_⟩,.refl,?_⟩⟩
    · intro c _ _; exact ⟨Or.inl,fun h => h.elim id (fun e => e.symm ▸ used)⟩
    · intro c _ _ z _; rw [p.block,ite_eq_right (fun h => empty h.2)]

private theorem wrMapped (f : Flow r k l (wrFoot sp i)) (top : sp.toNat ≤ 0x1600000)
    (map : Direct.Mapped r k root) : Direct.Mapped r l root := by
  apply f.mapped map
  intro x tab bad
  have lo : 0x1a00000 ≤ x.toNat := tab.1
  have hi : x.toNat < 0x21a00000 := tab.2
  have hx := wrFoot.small _ _ bad
  unfold WriteKernelMask StackPart RamfsBytes at hx; omega

private theorem wrInputByte (f : Flow r k l (wrFoot sp i)) (hj : j < 8388608) :
    (r.state l).cpu.external[io.byte j]? = (r.state k).cpu.external[io.byte j]? := by
  have eq := byteLoc (io:=io) hj
  have := io.high
  have := io.low
  apply f.frame _ (.inl (by omega))
  intro bad
  have := i.isLt; have := inodeAt_val i
  unfold wrFoot StackPart at bad; omega

end Ramfs

namespace Ramfs
variable {io : KernelBuffer}
variable {r : KernelRun} {k l t u n d off j b pos g c : Nat} {root sp ret p a w src v : Word}
  {i q : Slot} {m m' m₁ m₂ : Ram}

structure CanWrite (m : Ram) (i : Slot) (off n : Nat) : Prop where
  inv : RamfsInvariants m
  pages : ReadPool m
  aligned : (pool m).toNat%4096 = 0
  live : generation m i ≠ 0
  index : i.val ≠ 0
  limit : off+n ≤ 8388608

structure WriteInputs (io : KernelBuffer) (r : KernelRun) (k : Nat) (root ret : Word) (i : Slot) (off n : Nat) : Prop where
  saved : Saved r k root ret .wr 9
  spec : CanWrite (r.state k).cpu.external i off n
  resident : Resident (r.state k).cpu.external
  tables : LiveTables (r.state k).cpu.external
  buf : Clearable (r.state k).cpu.external io.base n
  map : Direct.Mapped r k root
  room : Space (r.state k).cpu.external (reg (stage r (k+7)) 4-72) 2
  top : (reg (stage r k) 4).toNat ≤ 0x1600000

structure WritePrefix (io : KernelBuffer) (r : KernelRun) (k l : Nat) (i : Slot) (off d : Nat) : Prop where
  flow : Flow r (k+7) l (wrFoot (reg (stage r (k+7)) 4) i)
  bytes : ByteTrace io (r.state k).cpu.external (r.state l).cpu.external i off d

private theorem WritePrefix.full (a : WritePrefix io r k l i off d) (s : Saved r k root ret .wr 9) :
    Flow r k l (wrFoot (reg (stage r k) 4) i) := by
  refine (s.flow.allow fun _ h => .inl h).trans (a.flow.allow ?_)
  intro x hx
  exact hx.imp_left fun h => ⟨h.1,Nat.lt_of_lt_of_le h.2 s.bound⟩

private theorem WritePrefix.stack (a : WritePrefix io r k l i off d)
    (env : WriteInputs io r k root ret i off n)
    (st : Flow r l t (StackPart (reg (stage r (k+7)) 4))) : WritePrefix io r k t i off d := by
  have top := Nat.le_trans env.saved.bound env.top
  refine ⟨a.flow.trans (st.allow fun _ h => .inl h),
    a.bytes.same (SameIndex.ofFlow st (sp:=reg (stage r (k+7)) 4) (fun _ => Or.inl))
      env.spec.pages env.spec.inv ?_⟩
  intro x hi
  exact st.frame _ (.inr (.inr hi)) (fun hit => by have := hit.2; omega)

private theorem SameIndex.identity (m : Ram) : SameIndex m m :=
  ⟨rfl,rfl,rfl,fun _ _ _ => rfl,fun _ _ _ => Iff.rfl⟩

private theorem copyChunk (o : Ordinary r) (env : WriteInputs io r k root ret i off n)
    (a : WritePrefix io r k l i off d) (lt : d < n)
    (s : WritablePage io r l t root (reg (stage r (k+7)) 4) i off n d b) :
    let count := chunk (off+d) (n-d)
    ∃ u, WrCursor r u root (reg (stage r (k+7)) 4) i io.base (num off) (num n) (d+count) ∧
      WritePrefix io r k u i off (d+count) := by
  let sp := reg (stage r (k+7)) 4
  let m := (r.state k).cpu.external
  let count := chunk (off+d) (n-d)
  have bound := env.spec.limit
  have pages := env.spec.pages
  have hi : sp.toNat ≤ 0x1600000 := Nat.le_trans env.saved.bound env.top
  have pre := a.flow.trans s.flow
  have full : Flow r k t (wrFoot (reg (stage r k) 4) i) := by
    refine (a.full env.saved).trans (s.flow.allow ?_)
    intro x hx; exact hx.imp_left fun h => ⟨h.1,Nat.lt_of_lt_of_le h.2 env.saved.bound⟩
  have ok := s.step.valid
  have oldCap : capacity (r.state l).cpu.external = capacity m := by rw [capacity,a.bytes.count]; rfl
  have newCap : capacity (r.state t).cpu.external = capacity m := by rw [capacity,wrWords full]; rfl
  rw [oldCap] at ok
  obtain ⟨u,cur,mv⟩ := wr_allocated (io:=io) o s.copy lt bound (by omega) (env.resident.flow full)
    (wrPool full pages) s.step.nz (by rw [newCap]; exact ok) (env.buf.flow full)
    (wrMapped full env.top env.map) (flowSpace full env.room)
  obtain ⟨positive,short,fit⟩ := chunk_bounds (off+d) (n:=n-d) (by omega)
  have loc : (sp-72).toNat+72 = sp.toNat := localLoc (d:=9) s.copy.locals.space (by decide) (by decide)
  have addr (j : Nat) : pageSrc (r.state t).cpu.external b (off+d) j =
      blockAddr m b ((off+d)%4096+j) := by
    rw [pageSrc,blockAddr,wrBase full]; rfl
  have outside : ∀ x, StackPart (sp-72) x ∨ Direct.Seen (pageSrc (r.state t).cpu.external b (off+d)) count x →
      StackPart sp x ∨ 2^32 ≤ x.toNat := by
    rintro x (stack|⟨j,hj,rfl⟩)
    · exact .inl ⟨stack.1,by have := stack.2; omega⟩
    · rw [addr]
      exact .inr (pages.pages b s.step.nz ok _ (by unfold count at hj; omega)).1
  have endFlow : Flow r t u (wrFoot sp i) :=
    mv.flow.allow fun _ h => (outside _ h).imp_right fun big => .inr (.inr big)
  refine ⟨u,cur,pre.trans endFlow,a.bytes.extend (b:=b) env.spec.inv ?_⟩
  refine ⟨s.step.extend (.identity _) (SameIndex.ofFlow mv.flow outside) (by omega),
    by omega,positive,fit,?_,?_⟩
  · intro j hj
    have byte := mv.copied j hj
    rw [addr,pageDst] at byte
    exact byte.trans (wrInputByte (io:=io) full (by omega))
  · intro c nz small z hz away
    have high := (pages.pages c nz small z hz).1
    have initial := s.initial c nz (by rw [oldCap]; exact small) z hz
    rw [blockAddr,a.bytes.base] at initial
    refine (mv.flow.frame _ (.inr (.inr high)) ?_).trans initial
    rintro (stack|⟨j,hj,eq⟩)
    · change StackPart (sp-72) _ at stack; have := stack.2; omega
    · rw [addr] at eq
      obtain ⟨same,byte⟩ := blockInject nz s.step.nz small ok hz (t':=(off+d)%4096+j) (by omega) eq
      omega

end Ramfs

namespace Ramfs
variable {io : KernelBuffer}
variable {r : KernelRun} {k l t u n d off j b pos g c : Nat} {root sp ret p a w src v : Word}
  {i q : Slot} {m m' m₁ m₂ : Ram}

structure CompletedChunks (io : KernelBuffer) (r : KernelRun) (k t : Nat) (root ret : Word) (i : Slot)
    (off n d : Nat) : Prop where
  stop : WriteStop r k t root ret i off d
  writes : WritePrefix io r k t i off d
  le : d ≤ n
  short : d < n → Exhausted (r.state t).cpu.external

private theorem SameIndex.full (s : SameIndex m m') (full : Exhausted m) : Exhausted m' := by
  intro b nz ok
  rw [s.capacityEq] at ok
  exact (s.bit b nz ok).mpr (full b nz ok)

theorem write_chunks (o : Ordinary r) (env : WriteInputs io r k root ret i off n)
    (cur : WrCursor r l root (reg (stage r (k+7)) 4) i io.base (num off) (num n) d)
    (a : WritePrefix io r k l i off d) (le : d ≤ n) :
    ∃ t done, CompletedChunks io r k t root ret i off n done := by
  suffices aux : ∀ fuel l d, n ≤ d+fuel →
      WrCursor r l root (reg (stage r (k+7)) 4) i io.base (num off) (num n) d →
      WritePrefix io r k l i off d → d ≤ n →
      ∃ t done, CompletedChunks io r k t root ret i off n done from aux n l d (by omega) cur a le
  intro fuel
  induction fuel with
  | zero =>
    intro u d bound step a le
    rw [show d = n by omega] at step a
    obtain ⟨stop,st⟩ := step.stop o env.spec.limit env.saved (a.flow.allow (wrFoot.small i))
    exact ⟨_,n,stop,a.stack env (.plain st),Nat.le_refl _,by intro; omega⟩
  | succ fuel ih =>
    intro u d budget step a le
    by_cases done : d = n
    · subst d
      obtain ⟨stop,st⟩ := step.stop o env.spec.limit env.saved (a.flow.allow (wrFoot.small i))
      exact ⟨_,n,stop,a.stack env (.plain st),Nat.le_refl _,by intro; omega⟩
    have lt : d < n := by omega
    have limit := env.spec.limit
    obtain ⟨page,still⟩ := wr_prepare o step lt limit (env.resident.flow (a.full env.saved))
    have h := a.stack env (.plain still)
    have full := h.full env.saved
    have aligned : (pool (r.state (u+16)).cpu.external).toNat%4096 = 0 := by
      rw [wrBase full]; exact env.spec.aligned
    obtain ⟨l,stop|⟨b,ready⟩⟩ := getWritable (io:=io) o page (env.resident.flow full) (env.tables.flow full)
      (wrPool full env.spec.pages) aligned h.bytes.toLedger env.spec.inv (wrMapped full env.top env.map)
      (flowSpace full env.room) (by omega) (Nat.le_trans env.saved.bound env.top)
    · obtain ⟨s,st,ex⟩ := stop
      have endWrite := h.stack env st
      have info := SameIndex.ofFlow st (sp:=reg (stage r (k+7)) 4) (fun _ => Or.inl)
      exact ⟨l,d,⟨env.saved,s.pc,endWrite.flow.allow (wrFoot.small i),s.ptr,s.size,s.bx,s.count⟩,
        endWrite,le,fun _ => info.full ex⟩
    · obtain ⟨t,after,next⟩ := copyChunk o env h lt ready
      have := chunk_bounds (off+d) (by omega : 0 < n-d)
      exact ih t _ (by omega) after next (by omega)

private theorem writeBegin (o : Ordinary r) (s : WriteLoopStart r k root ret (num off) (num n))
    (env : WriteInputs io r k root ret i off n) (pos : 0 < n)
    (arg : lo (stage r k) 7 = BitVec.ofNat 32 i.val) (dx : reg (stage r k) 2 = io.base) :
    ∃ t, WrCursor r t root (reg (stage r (k+7)) 4) i io.base (num off) (num n) 0 ∧
      WritePrefix io r k t i off 0 := by
  have lt : off < 8388608 := by have := env.spec.limit; omega
  obtain ⟨l,setup,zeros⟩ := ramfs_write_gap o s env.resident arg env.spec.inv env.spec.pages
    env.map env.room env.top lt
  obtain ⟨cur,fl⟩ := ramfs_write_init_tail o setup env.tables
  rw [dx] at cur
  have full : Flow r k l (fun x => StackPart (reg (stage r k) 4) x ∨
      gapBytes (r.state k).cpu.external i off x) := by
    refine (s.saved.flow.allow fun _ h => .inl h).trans (setup.flow.allow ?_)
    intro x hx; exact hx.imp_left fun h => ⟨h.1,Nat.lt_of_lt_of_le h.2 s.saved.bound⟩
  have beginTrace := ByteTrace.start (io:=io) env.spec.inv env.spec.pages env.top lt full zeros
  have start : WritePrefix io r k l i off 0 :=
    ⟨setup.flow.allow fun _ h => h.imp_right (fun g => .inr (.inr g.1)),beginTrace⟩
  exact ⟨_,cur,start.stack env fl⟩

end Ramfs

namespace Ramfs
variable {io : KernelBuffer}
variable {r : KernelRun} {k l t n d off : Nat} {root ret sp : Word} {i : Slot} {m m' : Ram}

structure KernelWrite (io : KernelBuffer) (r : KernelRun) (k t : Nat) (root ret : Word) (i : Slot)
    (off n d : Nat) : Prop where
  result : SyscallResult r k t root ret (reg (stage r k) 4) (if d = 0 then noSpace else num d)
    (WriteKernelMask (reg (stage r k) 4))
  le : d ≤ n
  exhausted : d < n → Exhausted (r.state t).cpu.external
  pages : d ≠ 0 → WritePages (r.state k).cpu.external (r.state t).cpu.external i io.byte off d
  bytes : ByteTrace io (r.state k).cpu.external (r.state t).cpu.external i off d
  flow : Flow r k t (fun x => wrFoot (reg (stage r k) 4) i x ∨ d ≠ 0 ∧ sizeMask i x)

theorem ramfs_write_kernel (o : Ordinary r) (h : Entering r k root 0x203470 ret 15)
    (space : Space (r.state k).cpu.external (reg (stage r k) 4) 17)
    (live : Resident (r.state k).cpu.external) (tables : LiveTables (r.state k).cpu.external)
    (map : Direct.Mapped r k root) (buf : Clearable (r.state k).cpu.external io.base n)
    (arg : lo (stage r k) 7 = BitVec.ofNat 32 i.val)
    (si : reg (stage r k) 6 = num off) (dx : reg (stage r k) 2 = io.base)
    (cx : reg (stage r k) 1 = num n) (pos : 0 < n)
    (spec : CanWrite (r.state k).cpu.external i off n) :
    ∃ t d, KernelWrite io r k t root ret i off n d := by
  have bound := spec.limit
  have nz : num n ≠ 0 := by
    intro e
    have a := wordValue (n:=n) (by omega)
    rw [e] at a
    change 0 = n at a; omega
  have fit : ¬ tooLarge (num off) (num n) := by
    rw [tooLarge,wordValue (by omega),wordValue (by omega)]; omega
  have s := ramfs_write_kernel_start o h si cx
  rw [ite_eq_right nz,ite_eq_right fit] at s
  have room : Space (r.state k).cpu.external (reg (stage r (k+7)) 4-72) 2 := by
    have free := space.rest.rest.rest.rest.rest.rest.rest.rest.rest.rest.rest.rest.rest.rest.rest
    have eq : reg (stage r k) 4-8-8-8-8-8-8-8-8-8-8-8-8-8-8-8 = reg (stage r (k+7)) 4-72 := by
      rw [s.saved.pos]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact congrArg (reg (stage r k) 4 + ·) (by decide)
    rw [←eq]; exact free
  have top : (reg (stage r k) 4).toNat ≤ 0x1600000 := by have := h.stack.words.first.hi; omega
  have env : WriteInputs io r k root ret i off n := ⟨s.saved,spec,live,tables,buf,map,room,top⟩
  obtain ⟨u,cur,start⟩ := writeBegin o s env pos arg dx
  obtain ⟨l,d,walk⟩ := write_chunks o env cur start (by omega)
  have before := walk.writes.full s.saved
  have le := walk.le
  obtain ⟨t,answer,tail,size⟩ := ramfs_write_return o walk.stop h.low (live.flow before) (by omega)
  rw [wrSize before i] at size
  have idx := sizeIndex tail
  have trace := walk.writes.bytes.same idx spec.pages spec.inv (by
    intro x hi
    apply tail.frame _ (.inr (.inr hi))
    intro bad; have := (sizeMask_small i _ bad.2).2; omega)
  refine ⟨t,d,answer,le,fun lt => idx.full (walk.short lt),?_,trace,
    (before.allow fun _ h => .inl h).trans (tail.allow fun _ h => .inr h)⟩
  intro nz
  rw [ite_eq_right nz] at size
  exact trace.finish before tail spec.live spec.index (by omega) (by omega) size spec.inv spec.pages

end Ramfs

namespace Ramfs
variable {io : KernelBuffer}
variable {r : KernelRun} {k t n d off : Nat} {root ret : Word} {i : Slot} {m m' : Ram}

theorem KernelWrite.stopped (w : KernelWrite io r k t root ret i off n d) (zero : d = 0)
    (inv : RamfsInvariants (r.state k).cpu.external) :
    let m := (r.state k).cpu.external
    let m' := (r.state t).cpu.external
    RamfsInvariants m' ∧ SameIndex m m' ∧ (∀ q, fileSize m' q = fileSize m q) ∧
      ∀ q pos, pos < fileSize m q → ramfsByte m' q pos = ramfsByte m q pos := by
  let m := (r.state k).cpu.external
  let m' := (r.state t).cpu.external
  have info : SameIndex m m' := w.bytes.empty zero
  have fl : Flow r k t (wrFoot (reg (stage r k) 4) i) :=
    w.flow.allow fun _ h => h.elim id (fun h => False.elim (h.1 zero))
  have size (q : Slot) : fileSize m' q = fileSize m q := wrSize fl q
  have gen (q : Slot) : generation m' q = generation m q := by
    have := i.isLt; have := inodeAt_val i
    have := q.isLt; have := inodeAt_val q
    exact wrFoot.load fl (fun _ h => h) _ _ (by omega) (by omega) (by omega)
  refine ⟨?_,info,size,?_⟩
  · change RamfsInvariants m'
    refine ⟨w.bytes.cursor,fun q => (size q).symm ▸ inv.size q,?_,?_,fun a b => w.bytes.unique a b,?_⟩
    · intro q live
      rw [gen] at live
      have := i.isLt; have := inodeAt_val i
      have := q.isLt; have := inodeAt_val q
      have addr : (inodeAt q+24).toNat = (inodeAt q).toNat+24 := Pipes.small_add (a:=inodeAt q) (i:=24) (by omega)
      have eq : parent m' q = parent m q :=
        wrFoot.load fl (fun _ h => h) _ _ (by omega) (by omega) (by omega)
      rw [eq]; exact inv.parents q live
    · intro q j b h
      rw [gen,size,info.capacityEq]
      exact inv.valid (info.back h)
    · intro b nz ok
      rw [info.capacityEq] at ok
      rw [info.bit b nz ok,inv.bitmap b nz ok]
      exact ⟨fun ⟨q,j,h⟩ => ⟨q,j,info.transport h⟩,fun ⟨q,j,h⟩ => ⟨q,j,info.back h⟩⟩
  · intro q pos small
    change pos < fileSize m q at small
    change ramfsByte m' q pos = ramfsByte m q pos
    have bound : fileSize m q ≤ 8388608 := inv.size q
    have hj : pos/4096 < 2048 := by omega
    simp only [ramfsByte,info.slot q _ hj]
    by_cases hole : blockNo m q (pos/4096) = 0
    · simp [hole]
    rw [ite_eq_right hole,ite_eq_right hole]
    have old : owns m q (pos/4096) (blockNo m q (pos/4096)) := ⟨hj,hole,rfl⟩
    rw [physical,physical,blockAddr,info.base]
    apply congrArg (fun x : Option UInt8 => x.getD 0)
    apply w.bytes.unchanged _ hole (inv.valid old).2.2.2 _ (by omega)
    rintro ⟨j,other,hit⟩
    obtain ⟨rfl,rfl⟩ := inv.unique old (info.back other)
    rcases hit with fresh|gap|payload
    · exact hole fresh
    · change fileSize m _ ≤ _ ∧ _ at gap; omega
    · omega

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k t off n done : Nat} {root ret : Word} {io : KernelBuffer} {i : Slot}

theorem ramfsWrite_byte_spec (run : KernelWrite io r k t root ret i off n done)
    (inv : RamfsInvariants (r.state k).cpu.external) (positive : done ≠ 0) :
    let m := (r.state k).cpu.external
    let m' := (r.state t).cpu.external
    (∀ pos < max (fileSize m i) (off+done), ramfsByte m' i pos =
      if pos < off then (if fileSize m i ≤ pos then 0 else ramfsByte m i pos)
      else if pos < off+done then ramReadByte m (io.byte (pos-off)) else ramfsByte m i pos) ∧
    (∀ q, q ≠ i → ∀ pos < 8388608, ramfsByte m' q pos = ramfsByte m q pos) ∧
    RamfsInvariants m' ∧ (∀ x : Word, x.toNat < 0x222ae0 → m'[x]? = m[x]?) := by
  obtain ⟨data,other,post⟩ := (run.pages positive).byte_spec inv
  refine ⟨data,other,post,?_⟩
  intro x lo
  exact run.result.flow.frame _ (.inl (by omega)) (by unfold WriteKernelMask StackPart RamfsBytes; omega)

end Ramfs

end JobChannel.HTTPS.Agent.Low
