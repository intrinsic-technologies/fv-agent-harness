import Harness.Proofs.ElfLookup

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

variable {ph : Phase} {f : Body ph} {file : FileData} {index : Word} {z : Prop}

def PageArgs (f : Body ph) (k : Nat) :=
  Space (M f.r k) (R f.r k 4) 7 ∧ R f.r k 7 = Roles.procAddr f.c.who ∧ pageVA (R f.r k 6)

theorem pageRun (maps : UserMapPageCb f.r f.root) (h : Invocation f k 0x2053e0 ret)
    (args : PageArgs f k) (ok : ph ≠ .validate := by intro eq; cases eq) :
    BackTo f k ret := by
  obtain ⟨l,v,_⟩ := maps.run h.dest rfl h.top args.1 h.low args.2.1 rfl args.2.2
  refine ⟨l,v.dest,v.ptr,v.keep,v.trail.widen ?_⟩
  intro y hit
  have w := mapInSlot f.c.who args.2.2 y hit
  have move : loadChanges f.c.who f.c.sp y :=
    Or.imp_left (fun h₁ => ⟨h₁.1,Nat.lt_of_lt_of_le h₁.2 h.le⟩) w
  cases ph
  · contradiction
  · exact move
  · exact .inl move

variable {f : Body .load}

def ZeroArgs (f : Body .load) (k : Nat) :=
  Direct.Mapped f.r k f.root ∧ Space (M f.r k) (R f.r k 4) 1 ∧
  ∃ dst n, Clearable (M f.r k) dst n ∧ 0 < n ∧
    R f.r k 7 = dst + Direct.directOffset ∧ (R f.r k 6).setWidth 8 = 0 ∧ R f.r k 2 = num n ∧
    (c6iMetalLayout.slotBase f.c.who).toNat ≤ dst.toNat ∧
    dst.toNat + n ≤ (c6iMetalLayout.slotBase f.c.who).toNat + 0x4000000

theorem zeroRun (o : Ordinary f.r) (h : Invocation f k 0x206ef0 ret)
    (args : ZeroArgs f k) : BackTo f k ret := by
  obtain ⟨map,room,dst,n,clear,pos,di,si,dx,lo,hi⟩ := args
  obtain ⟨l,v,_⟩ := zeroBSS o ⟨h.dest,.start room h.top,h.low⟩ map clear pos di si dx
  refine ⟨l,v.dest,v.rsp,v.callee,trailOfFlow v.flow ?_⟩
  rintro x (stk|out)
  · exact .inl ⟨stk.1,Nat.lt_of_lt_of_le stk.2 h.le⟩
  · exact .inr (.inr ⟨Nat.le_trans lo out.1,Nat.lt_of_lt_of_le out.2 hi⟩)

def spill (f : Body .load) := f.c.sp-40

def nested (f : Body .load) (k : Nat) : Body .load :=
  ⟨f.r,f.root,k,⟨spill f,f.c.info,f.c.who⟩⟩

structure LoadAccess (f : Body .load) (depth : Nat) (file : FileData) : Prop where
  lookup : LookupAccess f
  at2062c1 : Guard f op2062c1
  at2062c5 : Guard f op2062c5
  at2062d4 : Guard f op2062d4
  at2062e8 : Guard f op2062e8
  at2062f5 : Guard f op2062f5
  at2062f9 : Guard f op2062f9
  at206300 : Guard f op206300
  at206304 : Guard f op206304
  at20630b : Guard f op20630b
  at206312 : Guard f op206312
  at206316 : Guard f op206316
  at206327 : Guard f op206327
  at20632b : Guard f op20632b
  at206346 : Guard f op206346
  args206346 : Calls f 0x2053e0 0x20634b (PageArgs f)
  at206360 : Guard f op206360
  at206391 : Guard f op206391
  args206391 : Calls f 0x206ef0 0x206396 (ZeroArgs f)
  at2063a6 : Guard f op2063a6
  at2063b3 : Guard f op2063b3
  at2063c1 : Guard f op2063c1
  args2063c1 : Calls f 0x2056b0 0x2063c6 ((fun j => Cell (M f.r j) (R f.r j 4-8)))
  at2063e5 : Guard f op2063e5
  at206415 : Guard f op206415
  at20641d : Guard f op20641d
  at206421 : Guard f op206421
  at206433 : Guard f op206433
  at20643c : Guard f op20643c
  at206440 : Guard f op206440
  at206446 : Guard f op206446
  args206446 : Calls f 0x203380 0x20644b (fun i => FileArgs (nested f i) depth i)
  at206456 : Guard f op206456
  at206470 : Guard f op206470
  at206483 : Guard f op206483
  at20648d : Guard f op20648d
  at206491 : Guard f op206491
  at2064b9 : Guard f op2064b9
  args2064b9 : Calls f 0x206e60 0x2064be (fun i => MemArgs (nested f i) i)
  at2064c5 : Guard f op2064c5
  at2064cb : Guard f op2064cb
  at2064d5 : Guard f op2064d5
  at2064df : Guard f op2064df
  at2064e7 : Guard f op2064e7
  at2064eb : Guard f op2064eb
  at2064ef : Guard f op2064ef
  at2064fa : Guard f op2064fa
  at20650a : Guard f op20650a

structure LoadBodyAccess (f : Body .load) (depth : Nat) (file : FileData) : Prop
    extends LoadAccess f depth file where
  room : 0x1200000 + 72 ≤ f.c.sp.toNat ∧ f.c.sp.toNat ≤ 0x1600000
  stack : (R f.r f.first 4).toNat ≤ (spill f).toNat

theorem LoadAccess.withFrame (g : LoadAccess f depth file)
    (start : Point f f.first 0x2062c1) (hi : f.c.sp.toNat ≤ 0x1600000)
    (ptr : R f.r f.first 4 = f.c.sp - 72) : LoadBodyAccess f depth file := by
  have bound : frame f.c f.r f.first := (g.at2062c1 start).2.2
  unfold frame at bound
  refine ⟨g,⟨by omega,hi⟩,?_⟩
  rw [ptr,spill,BitVec.toNat_sub,BitVec.toNat_sub,show (72 : Word).toNat = 72 from rfl,
    show (40 : Word).toNat = 40 from rfl]
  omega

structure Segment (f : Body .load) (index : Word) (k : Nat) (p : Word) : Prop extends Point f k p where
  saved : D f.r k (spill f) 64 = index

def Within (f : Body .load) (index p : Word) (z : Prop) :=
  ∀ {k}, Segment f index k p → z

def Tracking (f : Body .load) (index p : Word) (d : BitVec 5) (v : Word) (z : Prop) :=
  ∀ {k}, Segment f index k p → R f.r k d = v → z

theorem segmentLoop {d : BitVec 5} (body : ∀ {j}, Segment f index j p →
    (∀ {l}, Segment f index l p → (R f.r j d).toNat < (R f.r l d).toNat → z) → z) :
    Within f index p z := by
  have go (n : Nat) : ∀ {j}, Segment f index j p → 2^64 - (R f.r j d).toNat ≤ n → z := by
    induction n with
    | zero =>
      intro j _ bound
      have := (R f.r j d).isLt
      omega
    | succ n ih =>
      intro j h bound
      exact body h fun next lt => ih next (by omega)
  exact fun {_} h => go (2^64) h (by omega)

theorem segmentCases {b : Bool} (h : Segment f index k (if b then p else q)) :
    Segment f index k p ∨ Segment f index k q := by
  cases b
  · exact .inr h
  · exact .inl h

theorem LoadBodyAccess.addr (g : LoadBodyAccess f depth file) :
    (spill f).toNat + 40 = f.c.sp.toNat := by
  have := g.room
  unfold spill
  rw [BitVec.toNat_sub,show (40 : Word).toNat = 40 from rfl]
  omega

theorem LoadBodyAccess.keep (g : LoadBodyAccess f depth file)
    (tr : Trail f.r k l (loadChanges f.c.who (spill f))) :
    D f.r l (spill f) 64 = D f.r k (spill f) 64 := by
  have := g.addr
  have := g.room
  have := layoutData f.c.who
  apply tr.read _ _ (by omega)
  intro y hit
  unfold area at hit
  unfold loadChanges Sched.localStack pageChanges procBytes leaves userBytes area
  omega

theorem Segment.plain (h : Segment f index k p) (o : Ordinary f.r) (g : LoadBodyAccess f depth file)
    (op : Op .load) (pc : op.pc = p) (gd : ∀ c, op.guard c f.r k) (stk : 4 ∉ op.kill)
    (bp : 5 ∉ op.kill := by decide) :
    Segment f index (k+1) (op.next f.r k) ∧ Unchanged f.r k (k+1) op.kill := by
  have a := h.toPoint.step o op pc (gd f.c) stk (by intro eq; cases eq) bp
  have b := op.sound o (Transfer.rebase h.dest pc.symm) (gd (nested f k).c)
  exact ⟨⟨a.1,(g.keep b.2.1).trans h.saved⟩,a.2⟩

theorem Segment.invoke (h : Segment f index k p) (g : LoadBodyAccess f depth file)
    (e : Pushed f.r k f.root q (R f.r k 4-8) ret) (low : ret.toNat < 2^32)
    (run : Invocation f (k+1) q ret → Invocation (nested f (k+1)) (k+1) q ret →
      BackTo (nested f (k+1)) (k+1) ret) :
    ∃ l, Segment f index l ret ∧ ∀ d, callee d → d ≠ 4 → R f.r l d = R f.r k d := by
  have le : (R f.r k 4).toNat ≤ (spill f).toNat := by rw [h.ptr]; exact g.stack
  have sub := g.addr
  obtain ⟨fl,lim⟩ := Transfer.pushAt e le
  have tr : Trail f.r k (k+1) (loadChanges f.c.who (spill f)) :=
    trailOfFlow fl fun _ => Or.inl
  have top : Contains (M f.r (k+1)) (R f.r (k+1) 4) ret := by
    unfold Sched.R; rw [e.ptr]; exact ⟨e.keep e.entry,e.top⟩
  have inc (y) : loadChanges f.c.who (spill f) y → Phase.load.mask f.c y :=
    Or.imp_left (fun st => ⟨st.1,Nat.lt_of_lt_of_le st.2 (by omega)⟩)
  obtain ⟨l,v⟩ := run ⟨e.dest,top,low,Nat.le_trans lim (by omega),h.trail.trans (tr.widen inc)⟩
    ⟨e.dest,top,low,lim,.refl⟩
  have path := tr.trans v.trail
  have keep (d) (hd : callee d) (ne : d ≠ 4) : R f.r l d = R f.r k d :=
    (v.keep d hd ne).trans (e.regs d ne)
  have base := (keep 5 (by decide) (by decide)).trans (h.base rfl)
  refine ⟨l,⟨⟨v.dest,h.trail.trans (path.widen inc),?_,(by intro eq; cases eq),fun _ => base⟩,
    (g.keep path).trans h.saved⟩,keep⟩
  refine v.ptr.trans ?_
  change reg (stage f.r (k+1)) 4 + 8 = _
  rw [e.ptr,BitVec.sub_add_cancel]
  exact h.ptr

theorem spillPos (h : Point f k p) :
    R f.r k 5 + (0xb0#8).signExtend 64 = spill f := by
  rw [h.base rfl,BitVec.add_assoc,spill,BitVec.sub_eq_add_neg]
  rfl

theorem beginSegment (o : Ordinary f.r) (g : LoadBodyAccess f depth file) (h : Point f k 0x2062f5) :
    Segment f (R f.r k 6) (k+1) 0x2062f9 := by
  have gd := g.at2062f5 h
  have eq : (AddrMode.base 5 (.d8 0xb0)).addr (stage f.r k) 0x2062f9 = spill f := spillPos h
  have wr := gd.1
  have hi := gd.2.1
  rw [eq] at wr hi
  obtain ⟨_,after,_,_,_,_⟩ := Trap.store64Step o h.dest 0x48 (by decide) (.base 5 (.d8 0xb0))
    (by decide) rfl rfl 6 b2062f5 eq wr hi
  exact ⟨(h.step o op2062f5 rfl gd (by decide) (by intro eq; cases eq)).1,
    memLoad_after_store_self after hi (by decide) (by decide)⟩

theorem endSegment (o : Ordinary f.r) (g : LoadBodyAccess f depth file)
    (h : Segment f index k 0x2064ef) : Point f (k+1) 0x2064f3 ∧ R f.r (k+1) 6 = index := by
  have rd := g.at2064ef h.toPoint
  have eq : (AddrMode.base 5 (.d8 0xb0)).addr (stage f.r k) 0x2064f3 = spill f :=
    spillPos h.toPoint
  have val : Changed f.r k f.root 0x2064f3 6 (D f.r k (spill f) 64) :=
    Dispatch.load64Step o h.dest 0x48 (by decide) 6 (.base 5 (.d8 0xb0)) (by decide) rfl rfl
      b2064ef eq (eq ▸ rd)
  exact ⟨(h.toPoint.step o op2064ef rfl rd (by decide) (by intro eq; cases eq)).1,
    val.val.trans h.saved⟩

theorem spill206300 (o : Ordinary f.r) (g : LoadBodyAccess f depth file)
    (h : Segment f index k 0x206300) :
    Segment f index (k+1) 0x206304 ∧ Unchanged f.r k (k+1) [] := by
  have gd := g.at206300 h.toPoint
  have v := h.toPoint.step o op206300 rfl gd (by decide) (by intro eq; cases eq)
  let r := f.r
  let root := f.root
  let a := (AddrMode.base 5 (.d8 0xa8)).addr (stage r k) 0x206304
  have wr : Writable (M r k) a 8 := gd.1
  have hi : a.toNat+8 ≤ 0x1600000 := gd.2.1
  have fl : Flow r k (k+1) (RangeMask a 8) := by
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h.dest 0x48 (by decide) (.base 5 (.d8 0xa8)) (by decide) rfl rfl 0 b206300 rfl wr hi
    exact f
  refine ⟨⟨v.1,Eq.trans ?_ h.saved⟩,v.2⟩
  have base := g.addr
  have lim := g.room
  have eq : a = f.c.sp - 48 := by
    change R f.r k 5 + (0xa8#8).signExtend 64 = _
    rw [h.base rfl,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  apply flowMemLoadEq fl _ 64 (by omega)
  intro j lt
  unfold RangeMask
  rw [small_add (by omega),eq,BitVec.toNat_sub,show (48 : Word).toNat = 48 from rfl]
  omega

theorem spill206312 (o : Ordinary f.r) (g : LoadBodyAccess f depth file)
    (h : Segment f index k 0x206312) :
    Segment f index (k+1) 0x206316 ∧ Unchanged f.r k (k+1) [] := by
  have gd := g.at206312 h.toPoint
  have v := h.toPoint.step o op206312 rfl gd (by decide) (by intro eq; cases eq)
  let r := f.r
  let root := f.root
  let a := (AddrMode.base 5 (.d8 0xa0)).addr (stage r k) 0x206316
  have wr : Writable (M r k) a 8 := gd.1
  have hi : a.toNat+8 ≤ 0x1600000 := gd.2.1
  have fl : Flow r k (k+1) (RangeMask a 8) := by
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h.dest 0x48 (by decide) (.base 5 (.d8 0xa0)) (by decide) rfl rfl 2 b206312 rfl wr hi
    exact f
  refine ⟨⟨v.1,Eq.trans ?_ h.saved⟩,v.2⟩
  have base := g.addr
  have lim := g.room
  have eq : a = f.c.sp - 56 := by
    change R f.r k 5 + (0xa0#8).signExtend 64 = _
    rw [h.base rfl,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  apply flowMemLoadEq fl _ 64 (by omega)
  intro j lt
  unfold RangeMask
  rw [small_add (by omega),eq,BitVec.toNat_sub,show (56 : Word).toNat = 56 from rfl]
  omega

theorem spill206327 (o : Ordinary f.r) (g : LoadBodyAccess f depth file)
    (h : Segment f index k 0x206327) :
    Segment f index (k+1) 0x20632b ∧ Unchanged f.r k (k+1) [] := by
  have gd := g.at206327 h.toPoint
  have v := h.toPoint.step o op206327 rfl gd (by decide) (by intro eq; cases eq)
  let r := f.r
  let root := f.root
  let a := (AddrMode.base 5 (.d8 0x98)).addr (stage r k) 0x20632b
  have wr : Writable (M r k) a 8 := gd.1
  have hi : a.toNat+8 ≤ 0x1600000 := gd.2.1
  have fl : Flow r k (k+1) (RangeMask a 8) := by
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h.dest 0x48 (by decide) (.base 5 (.d8 0x98)) (by decide) rfl rfl 0 b206327 rfl wr hi
    exact f
  refine ⟨⟨v.1,Eq.trans ?_ h.saved⟩,v.2⟩
  have base := g.addr
  have lim := g.room
  have eq : a = f.c.sp - 64 := by
    change R f.r k 5 + (0x98#8).signExtend 64 = _
    rw [h.base rfl,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  apply flowMemLoadEq fl _ 64 (by omega)
  intro j lt
  unfold RangeMask
  rw [small_add (by omega),eq,BitVec.toNat_sub,show (64 : Word).toNat = 64 from rfl]
  omega

theorem spill20632b (o : Ordinary f.r) (g : LoadBodyAccess f depth file)
    (h : Segment f index k 0x20632b) :
    Segment f index (k+1) 0x20632f ∧ Unchanged f.r k (k+1) [] := by
  have gd := g.at20632b h.toPoint
  have v := h.toPoint.step o op20632b rfl gd (by decide) (by intro eq; cases eq)
  let r := f.r
  let root := f.root
  let a := (AddrMode.base 5 (.d8 0x90)).addr (stage r k) 0x20632f
  have wr : Writable (M r k) a 8 := gd.1
  have hi : a.toNat+8 ≤ 0x1600000 := gd.2.1
  have fl : Flow r k (k+1) (RangeMask a 8) := by
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h.dest 0x48 (by decide) (.base 5 (.d8 0x90)) (by decide) rfl rfl 1 b20632b rfl wr hi
    exact f
  refine ⟨⟨v.1,Eq.trans ?_ h.saved⟩,v.2⟩
  have base := g.addr
  have lim := g.room
  have eq : a = f.c.sp - 72 := by
    change R f.r k 5 + (0x90#8).signExtend 64 = _
    rw [h.base rfl,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  apply flowMemLoadEq fl _ 64 (by omega)
  intro j lt
  unfold RangeMask
  rw [small_add (by omega),eq,BitVec.toNat_sub,show (72 : Word).toNat = 72 from rfl]
  omega

theorem spill206360 (o : Ordinary f.r) (g : LoadBodyAccess f depth file)
    (h : Segment f index k 0x206360) :
    Segment f index (k+1) 0x206368 ∧ Unchanged f.r k (k+1) [] := by
  have gd := g.at206360 h.toPoint
  have v := h.toPoint.step o op206360 rfl gd (by decide) (by intro eq; cases eq)
  let r := f.r
  let root := f.root
  let a := (AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x206368
  have wr : Writable (M r k) a 8 := gd.1
  have hi : a.toNat+8 ≤ 0x1600000 := gd.2.1
  have fl : Flow r k (k+1) (RangeMask a 8) := by
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    let addr := (show AddrMode from (.base 5 (.d8 0xd0))).addr (stage r k) 0x206368
    have w : Writable (stage r k).external.ram addr 8 := by rw [stage_ram]; exact wr
    obtain ⟨_,st⟩ := store h.dest 0x206368 ((0xfffffff4#32).signExtend 64) w
      (mov_m64_imm32_effect_step_data 0x206360 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0xfffffff4)
      (mov_m64_imm32_effect_exact_data 0x206360 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0xfffffff4)
      ⟨h.dest.pc,w.valid root⟩ b206360 (Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; change _ ∉ [Component.mem _ _,.rip]; simp)
    exact (rangeStore o h.dest.covered st hi).2.1
  refine ⟨⟨v.1,Eq.trans ?_ h.saved⟩,v.2⟩
  have base := g.addr
  have lim := g.room
  have eq : a = f.c.sp - 8 := by
    change R f.r k 5 + (0xd0#8).signExtend 64 = _
    rw [h.base rfl,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  apply flowMemLoadEq fl _ 64 (by omega)
  intro j lt
  unfold RangeMask
  rw [small_add (by omega),eq,BitVec.toNat_sub,show (8 : Word).toNat = 8 from rfl]
  omega

theorem spill206456 (o : Ordinary f.r) (g : LoadBodyAccess f depth file)
    (h : Segment f index k 0x206456) :
    Segment f index (k+1) 0x20645e ∧ Unchanged f.r k (k+1) [] := by
  have gd := g.at206456 h.toPoint
  have v := h.toPoint.step o op206456 rfl gd (by decide) (by intro eq; cases eq)
  let r := f.r
  let root := f.root
  let a := (AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x20645e
  have wr : Writable (M r k) a 8 := gd.1
  have hi : a.toNat+8 ≤ 0x1600000 := gd.2.1
  have fl : Flow r k (k+1) (RangeMask a 8) := by
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    let addr := (show AddrMode from (.base 5 (.d8 0xd0))).addr (stage r k) 0x20645e
    have w : Writable (stage r k).external.ram addr 8 := by rw [stage_ram]; exact wr
    obtain ⟨_,st⟩ := store h.dest 0x20645e ((0xfffffff8#32).signExtend 64) w
      (mov_m64_imm32_effect_step_data 0x206456 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0xfffffff8)
      (mov_m64_imm32_effect_exact_data 0x206456 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0xfffffff8)
      ⟨h.dest.pc,w.valid root⟩ b206456 (Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; change _ ∉ [Component.mem _ _,.rip]; simp)
    exact (rangeStore o h.dest.covered st hi).2.1
  refine ⟨⟨v.1,Eq.trans ?_ h.saved⟩,v.2⟩
  have base := g.addr
  have lim := g.room
  have eq : a = f.c.sp - 8 := by
    change R f.r k 5 + (0xd0#8).signExtend 64 = _
    rw [h.base rfl,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  apply flowMemLoadEq fl _ 64 (by omega)
  intro j lt
  unfold RangeMask
  rw [small_add (by omega),eq,BitVec.toNat_sub,show (8 : Word).toNat = 8 from rfl]
  omega

theorem spill206470 (o : Ordinary f.r) (g : LoadBodyAccess f depth file)
    (h : Segment f index k 0x206470) :
    Segment f index (k+1) 0x206478 ∧ Unchanged f.r k (k+1) [] := by
  have gd := g.at206470 h.toPoint
  have v := h.toPoint.step o op206470 rfl gd (by decide) (by intro eq; cases eq)
  let r := f.r
  let root := f.root
  let a := (AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x206478
  have wr : Writable (M r k) a 8 := gd.1
  have hi : a.toNat+8 ≤ 0x1600000 := gd.2.1
  have fl : Flow r k (k+1) (RangeMask a 8) := by
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    let addr := (show AddrMode from (.base 5 (.d8 0xd0))).addr (stage r k) 0x206478
    have w : Writable (stage r k).external.ram addr 8 := by rw [stage_ram]; exact wr
    obtain ⟨_,st⟩ := store h.dest 0x206478 ((0xfffffff2#32).signExtend 64) w
      (mov_m64_imm32_effect_step_data 0x206470 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0xfffffff2)
      (mov_m64_imm32_effect_exact_data 0x206470 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0xfffffff2)
      ⟨h.dest.pc,w.valid root⟩ b206470 (Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; change _ ∉ [Component.mem _ _,.rip]; simp)
    exact (rangeStore o h.dest.covered st hi).2.1
  refine ⟨⟨v.1,Eq.trans ?_ h.saved⟩,v.2⟩
  have base := g.addr
  have lim := g.room
  have eq : a = f.c.sp - 8 := by
    change R f.r k 5 + (0xd0#8).signExtend 64 = _
    rw [h.base rfl,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  apply flowMemLoadEq fl _ 64 (by omega)
  intro j lt
  unfold RangeMask
  rw [small_add (by omega),eq,BitVec.toNat_sub,show (8 : Word).toNat = 8 from rfl]
  omega

theorem spill206483 (o : Ordinary f.r) (g : LoadBodyAccess f depth file)
    (h : Segment f index k 0x206483) :
    Segment f index (k+1) 0x20648b ∧ Unchanged f.r k (k+1) [] := by
  have gd := g.at206483 h.toPoint
  have v := h.toPoint.step o op206483 rfl gd (by decide) (by intro eq; cases eq)
  let r := f.r
  let root := f.root
  let a := (AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x20648b
  have wr : Writable (M r k) a 8 := gd.1
  have hi : a.toNat+8 ≤ 0x1600000 := gd.2.1
  have fl : Flow r k (k+1) (RangeMask a 8) := by
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    let addr := (show AddrMode from (.base 5 (.d8 0xd0))).addr (stage r k) 0x20648b
    have w : Writable (stage r k).external.ram addr 8 := by rw [stage_ram]; exact wr
    obtain ⟨_,st⟩ := store h.dest 0x20648b ((0xfffffff8#32).signExtend 64) w
      (mov_m64_imm32_effect_step_data 0x206483 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0xfffffff8)
      (mov_m64_imm32_effect_exact_data 0x206483 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0xfffffff8)
      ⟨h.dest.pc,w.valid root⟩ b206483 (Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; change _ ∉ [Component.mem _ _,.rip]; simp)
    exact (rangeStore o h.dest.covered st hi).2.1
  refine ⟨⟨v.1,Eq.trans ?_ h.saved⟩,v.2⟩
  have base := g.addr
  have lim := g.room
  have eq : a = f.c.sp - 8 := by
    change R f.r k 5 + (0xd0#8).signExtend 64 = _
    rw [h.base rfl,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  apply flowMemLoadEq fl _ 64 (by omega)
  intro j lt
  unfold RangeMask
  rw [small_add (by omega),eq,BitVec.toNat_sub,show (8 : Word).toNat = 8 from rfl]
  omega

theorem spill2064c5 (o : Ordinary f.r) (g : LoadBodyAccess f depth file)
    (h : Segment f index k 0x2064c5) :
    Segment f index (k+1) 0x2064c9 ∧ Unchanged f.r k (k+1) [] := by
  have gd := g.at2064c5 h.toPoint
  have v := h.toPoint.step o op2064c5 rfl gd (by decide) (by intro eq; cases eq)
  let r := f.r
  let root := f.root
  let a := (AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x2064c9
  have wr : Writable (M r k) a 8 := gd.1
  have hi : a.toNat+8 ≤ 0x1600000 := gd.2.1
  have fl : Flow r k (k+1) (RangeMask a 8) := by
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h.dest 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0 b2064c5 rfl wr hi
    exact f
  refine ⟨⟨v.1,Eq.trans ?_ h.saved⟩,v.2⟩
  have base := g.addr
  have lim := g.room
  have eq : a = f.c.sp - 8 := by
    change R f.r k 5 + (0xd0#8).signExtend 64 = _
    rw [h.base rfl,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  apply flowMemLoadEq fl _ 64 (by omega)
  intro j lt
  unfold RangeMask
  rw [small_add (by omega),eq,BitVec.toNat_sub,show (8 : Word).toNat = 8 from rfl]
  omega

theorem spill2064cb (o : Ordinary f.r) (g : LoadBodyAccess f depth file)
    (h : Segment f index k 0x2064cb) :
    Segment f index (k+1) 0x2064d3 ∧ Unchanged f.r k (k+1) [] := by
  have gd := g.at2064cb h.toPoint
  have v := h.toPoint.step o op2064cb rfl gd (by decide) (by intro eq; cases eq)
  let r := f.r
  let root := f.root
  let a := (AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x2064d3
  have wr : Writable (M r k) a 8 := gd.1
  have hi : a.toNat+8 ≤ 0x1600000 := gd.2.1
  have fl : Flow r k (k+1) (RangeMask a 8) := by
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    let addr := (show AddrMode from (.base 5 (.d8 0xd0))).addr (stage r k) 0x2064d3
    have w : Writable (stage r k).external.ram addr 8 := by rw [stage_ram]; exact wr
    obtain ⟨_,st⟩ := store h.dest 0x2064d3 ((0xfffffff4#32).signExtend 64) w
      (mov_m64_imm32_effect_step_data 0x2064cb 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0xfffffff4)
      (mov_m64_imm32_effect_exact_data 0x2064cb 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0xfffffff4)
      ⟨h.dest.pc,w.valid root⟩ b2064cb (Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; change _ ∉ [Component.mem _ _,.rip]; simp)
    exact (rangeStore o h.dest.covered st hi).2.1
  refine ⟨⟨v.1,Eq.trans ?_ h.saved⟩,v.2⟩
  have base := g.addr
  have lim := g.room
  have eq : a = f.c.sp - 8 := by
    change R f.r k 5 + (0xd0#8).signExtend 64 = _
    rw [h.base rfl,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  apply flowMemLoadEq fl _ 64 (by omega)
  intro j lt
  unfold RangeMask
  rw [small_add (by omega),eq,BitVec.toNat_sub,show (8 : Word).toNat = 8 from rfl]
  omega

theorem spill2064e7 (o : Ordinary f.r) (g : LoadBodyAccess f depth file)
    (h : Segment f index k 0x2064e7) :
    Segment f index (k+1) 0x2064eb ∧ Unchanged f.r k (k+1) [] := by
  have gd := g.at2064e7 h.toPoint
  have v := h.toPoint.step o op2064e7 rfl gd (by decide) (by intro eq; cases eq)
  let r := f.r
  let root := f.root
  let a := (AddrMode.base 5 (.d8 0xc0)).addr (stage r k) 0x2064eb
  have wr : Writable (M r k) a 8 := gd.1
  have hi : a.toNat+8 ≤ 0x1600000 := gd.2.1
  have fl : Flow r k (k+1) (RangeMask a 8) := by
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h.dest 0x48 (by decide) (.base 5 (.d8 0xc0)) (by decide) rfl rfl 1 b2064e7 rfl wr hi
    exact f
  refine ⟨⟨v.1,Eq.trans ?_ h.saved⟩,v.2⟩
  have base := g.addr
  have lim := g.room
  have eq : a = f.c.sp - 24 := by
    change R f.r k 5 + (0xc0#8).signExtend 64 = _
    rw [h.base rfl,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  apply flowMemLoadEq fl _ 64 (by omega)
  intro j lt
  unfold RangeMask
  rw [small_add (by omega),eq,BitVec.toNat_sub,show (24 : Word).toNat = 24 from rfl]
  omega

end JobChannel.HTTPS.Agent.Low.ElfExec
