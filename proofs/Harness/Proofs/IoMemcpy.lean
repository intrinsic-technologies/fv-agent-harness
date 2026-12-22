import Harness.Proofs.CopyConcat
import Harness.Proofs.ChannelOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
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

namespace StackCopy
open X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow Protected StackPart virtualAt input output lowLoad lowStore
  highLoad highStore stackBelow memcpyStart atOffset copyClobbers rest)
open Pipes (Over Static Above)
open Loop Transfer
open Startup Startup.Window
open _root_.JobChannel.Harness (chunkMax)
variable {mem mem' : Ram} {l u j pos entry cut len : Nat} {P Q : Word → Prop}
variable {w z sp ret buf hub y : Word} {src dst : Nat → Word} {b : BitVec 8}
variable {d : Bool} {who : Fin 16} {live : Present}

def Place (x : Word) :=
  0x1200000 ≤ x.toNat ∧ x.toNat < 0x1600000 ∨
  2^32 ≤ x.toNat ∧ x.toNat < 2^38

theorem Place.bounds (h : Place x) : 0x629980 ≤ x.toNat ∧ x.toNat < 2^38 := by
  unfold Place at h
  omega

theorem Place.writable (h : Place x) (lo : x.toNat < 2^32) (live : (mem[x]?).isSome) :
    Writable mem x 1 := by
  unfold Place at h
  refine ⟨⟨by omega,by unfold ceiling; omega,?_⟩,?_⟩
  · intro i lt
    simpa [show i = 0 by omega] using live
  · intro i lt hit
    have high := hit.1
    rw [show i = 0 by omega,show x + BitVec.ofNat 64 0 = x by simp] at high
    have : 0x1600000 ≤ c6iMetalLayout.pageTables.base.toNat := by decide
    omega

theorem Place.protectedByte (a : Place x) : Protected x := by
  rcases a with h | h
  · exact .inl (by omega)
  · exact .inr (.inr h.1)

theorem readInput (o : Ordinary r) (h : Reached r k root 0x206e70)
    (map : Direct.Mapped r k root) (a : Place x) (eq : input (stage r k) = virtualAt x)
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

theorem writeOutput (h : Reached r k root 0x206e74)
    (map : Direct.Mapped r k root) (a : Place x) (eq : output (stage r k) = virtualAt x)
    (live : ((r.state k).cpu.external[x]?).isSome) :
    ∃ t, @Store (binding r k) root (stage r k) t 0x206e78 x 8 ((reg (stage r k) 7).setWidth 8) := by
  by_cases lo : x.toNat < 2^32
  · rw [virtualAt,ite_eq_left lo] at eq
    rw [←stage_ram] at live
    exact lowStore h eq (a.writable lo live)
  · rw [virtualAt,ite_eq_right lo] at eq
    exact highStore h map ⟨Nat.le_of_not_lt lo,a.bounds.2,live⟩ eq

theorem noIssue (kernel : Kernel) (h : EffectAt r k root t p a b)
    (place : Place a) : NoIssue r k := by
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

theorem physicalByte (kernel : Kernel) (cov : r.Covered k) (h : EffectAt r k root t p a b)
    (x : Word) (hx : Protected x) :
    (r.state (k+1)).cpu.external[x]? = (memStore (r.state k).cpu.external a b)[x]? := by
  letI := binding r k
  rw [Device.outside kernel cov (congrArg Prod.fst (h.processor kernel)) hx.excluded]
  change t.external.ram[x]? = _
  rw [h.ram,stage_ram]

theorem storeFlow (o : Ordinary r) (cov : r.Covered k) (h : EffectAt r k root t p a b)
    (place : Place a) : Flow r k (k+1) (fun x => x = a) := by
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
    exact noIssue o.booted h place
  · rw [ok.next o]
    exact h.fixed
  · intro j lo hi x low ne
    rw [show j = k by omega]
    exact keep x (.inl (by omega)) ne
  · intro x hx live
    rw [physicalByte o.booted cov h x hx]
    exact memStore_isSome _ _ _ _ live

structure Pair (r : KernelRun) (k : Nat) (root src dst : Word) : Prop where
  dest : Reached r (k+2) root 0x206e78
  flow : Flow r k (k+2) (fun x => x = dst)
  regs : ∀ j, j ≠ 7 → reg (stage r (k+2)) j = reg (stage r k) j
  copied : (r.state (k+2)).cpu.external[dst]? = (r.state k).cpu.external[src]?

theorem pair (o : Ordinary r) (h : Reached r k root 0x206e70)
    (map : Direct.Mapped r k root) (src : Place a) (dst : Place x)
    (ia : input (stage r k) = virtualAt a) (oa : output (stage r k) = virtualAt x)
    (read : ((r.state k).cpu.external[a]?).isSome)
    (write : ((r.state k).cpu.external[x]?).isSome) : Pair r k root a x := by
  have load := readInput o h map src ia read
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

structure Range (m : Ram) (src : Nat → Word) (len : Nat) : Prop where
  place : ∀ i < len, Place (src i)
  present : ∀ i < len, (m[src i]?).isSome
  linear : ∀ i < len, virtualAt (src 0) + num i = virtualAt (src i)

structure Batch (m : Ram) (src dst : Nat → Word) (len : Nat) : Prop where
  source : Range m src len
  target : Range m dst len
  separate : ∀ i < len, ∀ j < len, src i ≠ dst j
  unique : ∀ i < len, ∀ j < len, dst i = dst j → i = j

theorem Range.grow (a : Range (r.state k).cpu.external src len) (h : Flow r k l P) :
    Range (r.state l).cpu.external src len :=
  ⟨a.place,fun j lt => h.live _ (a.place j lt).protectedByte (a.present j lt),a.linear⟩

theorem Batch.grow (a : Batch (r.state k).cpu.external src dst len) (h : Flow r k l P) :
    Batch (r.state l).cpu.external src dst len :=
  ⟨a.source.grow h,a.target.grow h,a.separate,a.unique⟩

theorem Place.noTable (a : Place x) (t : TableBytes c6iMetalLayout x) : False := by
  have low : 0x1a00000 ≤ x.toNat := t.1
  have high : x.toNat < 0x21a00000 := t.2
  unfold Place at a
  omega

def loopPc (i len : Nat) : Word := if i < len then 0x206e70 else 0x206e80

structure Progress (r : KernelRun) (k l : Nat) (root : Word) (i len : Nat) : Prop where
  dest : Reached r l root (loopPc i len)
  val : reg (stage r l) 1 = num i
  regs : ∀ j, j ≠ 1 → j ≠ 7 → reg (stage r l) j = reg (stage r k) j

theorem byteStep (o : Ordinary r) (h : Reached r k root 0x206e70) (map : Direct.Mapped r k root)
    (batch : Batch (r.state k).cpu.external src dst len)
    (ax : reg (stage r k) 0 = virtualAt (dst 0)) (si : reg (stage r k) 6 = virtualAt (src 0))
    (cx : reg (stage r k) 1 = num i) (dx : reg (stage r k) 2 = num len)
    (lt : i < len) (cap : len ≤ 4096) :
    Progress r k (k+5) root (i+1) len ∧ Flow r k (k+5) (fun x => x = dst i) ∧
      (r.state (k+5)).cpu.external[dst i]? = (r.state k).cpu.external[src i]? := by
  have a := pair o h map (batch.source.place i lt) (batch.target.place i lt)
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

def Seen (dst : Nat → Word) (n : Nat) (x : Word) := ∃ j < n, x = dst j

structure Moved (r : KernelRun) (k l : Nat) (src dst : Nat → Word) (n : Nat)
    (P : Word → Prop) : Prop where
  flow : Flow r k l (fun x => P x ∨ Seen dst n x)
  copied : ∀ j < n, (r.state l).cpu.external[dst j]? = (r.state k).cpu.external[src j]?

theorem Range.take (a : Range mem src len) (le : i ≤ len) : Range mem src i :=
  ⟨fun j hj => a.place j (by omega),fun j hj => a.present j (by omega),
    fun j hj => a.linear j (by omega)⟩

theorem Batch.take (a : Batch mem src dst len) (le : i ≤ len) : Batch mem src dst i :=
  ⟨a.source.take le,a.target.take le,fun i hi j hj => a.separate i (by omega) j (by omega),
    fun i hi j hj => a.unique i (by omega) j (by omega)⟩

theorem Moved.mapped (a : Moved r k l src dst len P)
    (batch : Batch (r.state k).cpu.external src dst len)
    (map : Direct.Mapped r k root) (sep : ∀ x, TableBytes c6iMetalLayout x → ¬ P x) :
    Direct.Mapped r l root := by
  apply a.flow.mapped map
  intro x hit hx
  rcases hx with left | ⟨j,hj,rfl⟩
  · exact sep x hit left
  · exact (batch.target.place j hj).noTable hit

theorem Moved.advance (a : Moved r k l src dst i (fun _ => False))
    (batch : Batch (r.state k).cpu.external src dst len) (lt : i < len)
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

theorem byteLoop (o : Ordinary r) (h : Reached r k root 0x206e70) (map : Direct.Mapped r k root)
    (batch : Batch (r.state k).cpu.external src dst len)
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
    obtain ⟨next,step,done⟩ := byteStep o here
      (prev.mapped (batch.take (by omega)) map (fun _ _ => id)) (batch.grow prev.flow)
      ((run.regs 0 (by decide) (by decide)).trans ax)
      ((run.regs 6 (by decide) (by decide)).trans si) run.val
      ((run.regs 2 (by decide) (by decide)).trans dx) lt cap
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ⟨⟨next.dest,next.val,fun j n1 n7 =>
      (next.regs j n1 n7).trans (run.regs j n1 n7)⟩,prev.advance batch lt step done⟩

theorem Moved.weaken (a : Moved r k l src dst len P) (inc : ∀ x, P x → Q x) :
    Moved r k l src dst len Q :=
  ⟨a.flow.allow fun x h => h.imp_left (inc x),a.copied⟩

def Clear (src dst : Nat → Word) (n floor : Nat) : Prop :=
  ∀ i < n, floor ≤ (src i).toNat ∧ floor ≤ (dst i).toNat

theorem Clear.relax {cutoff smaller : Nat} (a : Clear src dst n cutoff)
    (le : smaller ≤ cutoff) : Clear src dst n smaller :=
  fun i hi => ⟨Nat.le_trans le (a i hi).1,Nat.le_trans le (a i hi).2⟩

theorem Moved.before (a : Moved r l u src dst len (StackPart sp))
    (b : Batch (r.state k).cpu.external src dst len) (front : Flow r k l (StackPart sp))
    (safe : Clear src dst len sp.toNat) : Moved r k u src dst len (StackPart sp) :=
  ⟨(front.allow fun _ => Or.inl).trans a.flow,fun j lt =>
    (a.copied j lt).trans (front.frame _ (b.source.place j lt).protectedByte
      (fun hit => Nat.not_lt_of_ge (safe j lt).1 hit.2))⟩

theorem Moved.after (a : Moved r k l src dst len (StackPart sp))
    (b : Batch (r.state k).cpu.external src dst len) (back : Flow r l u (StackPart sp))
    (safe : Clear src dst len sp.toNat) : Moved r k u src dst len (StackPart sp) :=
  ⟨a.flow.trans (back.allow fun _ => Or.inl),fun j lt =>
    (back.frame _ (b.target.place j lt).protectedByte
      (fun hit => Nat.not_lt_of_ge (safe j lt).2 hit.2)).trans (a.copied j lt)⟩

theorem Moved.keepWord {addr value : Word} (a : Moved r k l src dst len P)
    (c : Contains (r.state k).cpu.external addr value) (off : ∀ x, addr.toNat ≤ x.toNat →
      x.toNat < addr.toNat+8 → ¬ P x) (safe : Clear src dst len (addr.toNat+8)) :
    Contains (r.state l).cpu.external addr value := by
  have bd := c.hi
  apply Channel.flowContains a.flow c
  intro i hi bad
  have eq := Pipes.small_add (a := addr) (i := i) (by omega)
  rcases bad with hit|⟨j,hj,e⟩
  · exact off _ (by omega) (by omega) hit
  · have := (safe j hj).2
    rw [e] at eq; omega

theorem memcpy (o : Ordinary r) (h : Reached r k root 0x206e60)
    (map : Direct.Mapped r k root) (room : Cell (r.state k).cpu.external (sp-8))
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (low : ret.toNat < 2^32) (batch : Batch (r.state k).cpu.external src dst len)
    (di : reg (stage r k) 7 = virtualAt (dst 0)) (si : reg (stage r k) 6 = virtualAt (src 0))
    (dx : reg (stage r k) 2 = num len) (pos : 0 < len) (cap : len ≤ 4096)
    (safe : Clear src dst len (sp.toNat+8)) :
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
  obtain ⟨prog,mv⟩ := byteLoop o start.dest (map.keep (start.still.high.trans save.high)) ba
    (dest.trans ((save.regs 7 (by decide)).trans di))
    ((start.kept 6 (by decide)).trans ((save.regs 6 (by decide)).trans si)) cx
    ((start.kept 2 (by decide)).trans ((save.regs 2 (by decide)).trans dx)) pos cap (Nat.le_refl len)
  have done : Reached r (k+7+5*len) root 0x206e80 := by
    simpa only [loopPc,Nat.lt_irrefl,↓reduceIte] using prog.dest
  have rbp : Contains (r.state (k+7+5*len)).cpu.external (sp-8) (reg (stage r k) 5) :=
    mv.keepWord (Contains.move ⟨save.keep room,save.top⟩ start.still.frame)
      (fun _ _ _ h => h) (safe.relax (by have := stackBelow room; omega))
  have restore : Popped r (k+7+5*len) root 0x206e81 (sp-8) 5 (reg (stage r k) 5) :=
    pop o done ((prog.regs 4 (by decide) (by decide)).trans
      ((start.kept 4 (by decide)).trans save.ptr)) rbp
      0x5d (by unfold PopOpcode; decide) (by decide) (by constructor; decide; decide; kernel_rfl)
  have safe0 := safe.relax (Nat.le_add_right sp.toNat 8)
  have moved := (mv.weaken (Q := StackPart sp) (fun _ => False.elim)).before batch front safe0
  have after := (moved.keepWord top (fun _ ge _ hit => Nat.not_lt_of_ge ge hit.2) safe).move restore.below
  have back := leave o restore.dest (restore.ptr.trans (BitVec.sub_add_cancel _ _)) after low (by constructor; decide; decide; kernel_rfl)
  refine ⟨back.dest,back.val,?_,moved.after batch (.plain (restore.still.trans back.still)) safe0⟩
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

theorem invoke {toUser : Bool} (o : Ordinary r)
    (h : Reached r k root (Direct.atLoop toUser 0x205a47)) (map : Direct.Mapped r k root)
    (room : Space (r.state k).cpu.external sp 2) (ptr : reg (stage r k) 4 = sp)
    (batch : Batch (r.state k).cpu.external src dst len)
    (di : reg (stage r k) 7 = virtualAt (dst 0)) (si : reg (stage r k) 6 = virtualAt (src 0))
    (dx : reg (stage r k) 2 = num len) (pos : 0 < len) (cap : len ≤ 4096)
    (safe : Clear src dst len sp.toNat) :
    let l := k+(10+5*len)
    Reached r l root (Direct.atLoop toUser 0x205a4c) ∧ reg (stage r l) 4 = sp ∧
      (∀ j, j ∉ copyClobbers → reg (stage r l) j = reg (stage r k) j) ∧
      Moved r k l src dst len (StackPart sp) := by
  have entry : Pushed r k root 0x206e60 (sp-8) (Direct.atLoop toUser 0x205a4c) := by
    cases toUser
    · exact call o (p := 0x205a47) h (by rw [ptr]) room.fst 0x1414 (by constructor; decide; decide; kernel_rfl) (by decide)
    · exact call o (p := 0x205c77) h (by rw [ptr]) room.fst 0x11e4 (by constructor; decide; decide; kernel_rfl) (by decide)
  have bound := stackBelow room.fst
  have front := Flow.push entry (Nat.le_of_eq bound)
  obtain ⟨done,stack,regs,moved⟩ := memcpy (ret := Direct.atLoop toUser 0x205a4c) o entry.dest
    (map.keep entry.high) (entry.keep room.rest.fst) entry.ptr ⟨entry.keep entry.entry,entry.top⟩
    (by cases toUser <;> decide) (batch.grow front)
    ((entry.regs 7 (by decide)).trans di) ((entry.regs 6 (by decide)).trans si)
    ((entry.regs 2 (by decide)).trans dx) pos cap (by rw [bound]; exact safe)
  have widen : ∀ x, StackPart (sp-8) x → StackPart sp x :=
    fun x hx => ⟨hx.1,by have := hx.2; omega⟩
  dsimp only
  rw [show k+(10+5*len) = k+1+7+5*len+2 by omega]
  refine ⟨done,stack.trans (BitVec.sub_add_cancel _ _),?_,
    (moved.weaken widen).before batch front safe⟩
  exact fun j ne => (regs j ne).trans (entry.regs j (fun eq => ne (by rw [eq]; decide)))

theorem Range.restOf (a : Range mem src n) (lt : cut < n) : Range mem (rest src cut) (n-cut) := by
  refine ⟨fun j hj => a.place _ (by omega : cut+j < n),fun j hj =>
    a.present _ (by omega : cut+j < n),?_⟩
  intro j hj
  unfold rest
  rw [Nat.add_zero,←a.linear cut lt,BitVec.add_assoc,num_add,a.linear _ (by omega)]

theorem Batch.restOf (b : Batch mem src dst n) (lt : cut < n) :
    Batch mem (rest src cut) (rest dst cut) (n-cut) := by
  refine ⟨b.source.restOf lt,b.target.restOf lt,?_,?_⟩
  · intro i hi j hj
    exact b.separate (cut+i) (by omega) (cut+j) (by omega)
  · intro i hi j hj e
    exact Nat.add_left_cancel (b.unique (cut+i) (by omega) (cut+j) (by omega) e)

theorem Moved.append (b : Batch (r.state k).cpu.external src dst n) (le : cut ≤ n)
    (left : Moved r k l src dst cut P)
    (right : Moved r l u (rest src cut) (rest dst cut) (n-cut) P)
    (scratch : ∀ i < n, ¬ P (src i) ∧ ¬ P (dst i)) : Moved r k u src dst n P := by
  refine ⟨(left.flow.join right.flow).allow ?_,?_⟩
  · intro x hx
    rcases hx with (p | ⟨j,hj,hx⟩) | (p | ⟨j,hj,hx⟩)
    · exact .inl p
    · exact .inr ⟨j,by omega,hx⟩
    · exact .inl p
    · exact .inr ⟨cut+j,by omega,hx⟩
  · intro i hi
    by_cases early : i < cut
    · refine (right.flow.frame _ (b.target.place i hi).protectedByte ?_).trans
        (left.copied i early)
      rintro (p | ⟨j,hj,eq⟩)
      · exact (scratch i hi).2 p
      · have := b.unique i hi (cut+j) (by omega) eq
        omega
    · have atDst := right.copied (i-cut) (by omega)
      unfold rest at atDst
      rw [Nat.add_sub_of_le (by omega : cut ≤ i)] at atDst
      refine atDst.trans (left.flow.frame _ (b.source.place i hi).protectedByte ?_)
      rintro (p | ⟨j,hj,eq⟩)
      · exact (scratch i hi).1 p
      · exact b.separate i hi j (by omega) eq

theorem Moved.table (mv : Moved r k l src dst n (StackPart sp))
    (b : Batch (r.state k).cpu.external src dst n) (bound : sp.toNat ≤ 0x1600000)
    (x : Word) (hx : TableBytes c6iMetalLayout x) :
    (r.state l).cpu.external[x]? = (r.state k).cpu.external[x]? := by
  apply mv.flow.frame x (.inr (.inl hx))
  rintro (h | ⟨i,hi,rfl⟩)
  · have low : 0x1a00000 ≤ x.toNat := hx.1
    exact Nat.not_lt_of_ge (by omega) h.2
  · exact (b.target.place i hi).noTable hx

theorem Moved.row (mv : Moved r k l src dst n (StackPart sp))
    (b : Batch (r.state k).cpu.external src dst n)
    {who : Fin 16} (row : BulkRow who (r.state k).cpu.external) :
    BulkRow who (r.state l).cpu.external := by
  have eq (x : Word) (lo : x.toNat < 0x220000) :
      (r.state l).cpu.external[x]? = (r.state k).cpu.external[x]? := by
    apply mv.flow.frame x (.inl (by omega))
    rintro (h | ⟨i,hi,rfl⟩)
    · have := h.1; omega
    · have := (b.target.place i hi).bounds.1; omega
  exact row.preserve eq

end StackCopy
end JobChannel.HTTPS.Agent.Low
