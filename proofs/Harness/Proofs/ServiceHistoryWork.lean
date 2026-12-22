import Harness.Proofs.ServiceHistoryInterface

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}

def LocalWrite (r : Routine) (s : X86.State σ) (j : Nat) :=
  ((stackPtr s).toNat - r.depth ≤ j ∧ j < (stackPtr s).toNat - 48) ∨
    (0x100166694 ≤ j ∧ j < r.limit)

def KeepsZero (m m' : σ) :=
  memLoad m 0x1008a7750 32 = 0 → memLoad m' 0x1008a7750 32 = 0

theorem Delta.zeroWord (d : Delta m m' P) (free : Free P 0x1008a7750 0x1008a7754) :
    KeepsZero m m' := fun z => (d.load 0x1008a7750 32 (by decide) free).trans z

structure Work (r : Routine) (c : Region) (s t : X86.State σ) (pc : Nat) : Prop
    extends Binary.Site c t pc where
  pin : c.found image
  space : Space s r.depth
  path : Walk s t
  delta : Delta s.external t.external (Footprint r s)
  saved : Saved s t.external true 6
  sp : stackPtr t = slotSP s r.slots
  bp : gpr t 5 = slotSP s 1
  keepZero : KeepsZero s.external t.external

theorem enter (args : Entry r s state bs) (pin : c.found image)
    (h : Saving c s t i true 6) (p : Cursor c t u pc)
    (sp : gpr u 4 = slotSP s r.slots) (bp : gpr u 5 = slotSP s 1) :
    Work r c s u pc := by
  have := r.bounds
  refine ⟨p.toSite,pin,args.depth,h.path.join p.path,?_,p.mem.symm ▸ h.saved,sp,bp,?_⟩
  · rw [p.mem]
    exact h.delta.widen (by intro j f; left; unfold Spilled at f; unfold Below; omega)
  have room := args.depth
  unfold Space at room
  rw [p.mem]
  exact h.delta.zeroWord (by unfold Free Spilled; intros; omega)

theorem Work.region (h : Work r c s t pc) :
    (stackPtr t).toNat = (stackPtr s).toNat - r.slots*8 := by
  have := r.bounds
  rw [h.sp,h.space.slot _ (by omega)]

theorem Work.room (h : Work r c s t pc) : Space t 200 := by
  have := r.bounds
  have sp := h.region
  have d := h.space
  unfold Space at *
  omega

theorem Work.push (h : Work r c s t pc) : DataWritable t (pushAddr t) 8 := by
  have sp := h.room.push (by decide)
  have f := h.room
  unfold Space at f
  exact h.saved.live.write (.inr (by omega))

theorem Work.constants (h : Work r c s t pc) (init : Constants s.external) :
    Constants t.external := by
  apply init.move h.delta
  intro j _ hi f
  have := (Footprint.disjoint h.space f).2.2.2
  omega

theorem Work.table (h : Work r c s t pc) (init : Tools s.external) :
    Tools t.external := by
  apply init.move h.delta
  intro j _ hi f
  have := (Footprint.disjoint h.space f).2.2.2
  omega

theorem Work.input (h : Work r c s t pc) (args : Entry r s state bs)
    (fit : bs.length ≤ r.capacity) : Buffer t.external r.input bs := by
  have span : 0x100de7db0 ≤ r.input.toNat ∧ r.input.toNat + bs.length ≤ 0x1013e7db0 := by
    cases r
    · change bs.length ≤ 0x200000 at fit
      change 0x100de7db0 ≤ 0x100de7db0 ∧ 0x100de7db0 + bs.length ≤ _
      omega
    change bs.length ≤ 0x400000 at fit
    change 0x100de7db0 ≤ 0x100fe7db0 ∧ 0x100fe7db0 + bs.length ≤ _
    omega
  refine ⟨.inr (.inr (.inr span)),h.delta.bytes (args.data fit) (by omega) ?_⟩
  intro j lo hi f
  have := (Footprint.disjoint h.space f).2.2.1
  omega

theorem Work.move (h : Work r c s t pc) (p : Cursor c t u i)
    (sp : gpr u 4 = gpr t 4) (bp : gpr u 5 = gpr t 5) :
    Work r c s u i :=
  ⟨p.toSite,h.pin,h.space,h.path.join p.path,p.mem.symm ▸ h.delta,p.mem.symm ▸ h.saved,
    sp.trans h.sp,bp.trans h.bp,p.mem.symm ▸ h.keepZero⟩

theorem Work.extend (h : Work r c s t pc)
    (site : Binary.Site c u i) (path : Walk t u) (sp : stackPtr u = stackPtr t)
    (bp : gpr u 5 = gpr t 5) (d : Delta t.external u.external P)
    (owner : ∀ j, P j → LocalWrite r s j) (keep : KeepsZero t.external u.external) :
    Work r c s u i := by
  have depth := h.space
  have lim := r.bounds
  unfold Space at depth
  refine ⟨site,h.pin,h.space,h.path.join path,h.delta.trans (d.widen ?_),
    h.saved.later d (by decide) ?_,sp.trans h.sp,bp.trans h.bp,fun z => keep (h.keepZero z)⟩
  · intro j p
    have := owner j p
    unfold LocalWrite at this
    unfold Footprint Below
    omega
  intro j lo hi p
  have := owner j p
  unfold LocalWrite at this
  omega

theorem Work.call (h : Work r c s t pc) (p : CallResult c t u i P)
    (owner : ∀ j, P j → LocalWrite r s j) (keep : KeepsZero t.external u.external) :
    Work r c s u i :=
  h.extend p.toSite p.path p.sp (p.saved 5 (by decide)) p.delta owner keep

theorem Work.lib (h : Work r c s t pc) (p : CallResult c t u i (Below t n))
    (bound : n ≤ 200) : Work r c s u i := by
  have := r.bounds
  have sp := h.region
  have ok := h.room
  unfold Space at ok
  exact h.call p (by unfold Below LocalWrite; intros; left; omega)
    (p.delta.zeroWord (by unfold Free Below; intros; omega))

theorem Work.store [Separate σ] (h : Work r c s t pc) {value : BitVec n}
    (w : PutBlock t u j x value) (ok : Writable x (n/8))
    (owner : ∀ l, Span x (n/8) l → LocalWrite r s l) :
    Work r c s u j ∧ Delta t.external u.external (Span x (n/8)) ∧
      (n % 8 = 0 → n ≤ 128 → memLoad u.external x n = value) := by
  have d : Delta t.external u.external (Span x (n/8)) := w.mem.symm ▸ storeDelta _ t value ok
  refine ⟨h.extend ⟨w.ready,w.rip,h.wide,(d.live h.saved.live).code h.pin⟩
    (walk_one w.next) ?_ (by rw [w.regs]) d owner
      (d.zeroWord (by unfold Writable at ok; unfold Free Span; intros; omega)),d,?_⟩
  · change gpr u 4 = gpr t 4; rw [w.regs]
  intro whole lim
  rw [w.mem]
  exact h.saved.live.self t value ok whole lim

theorem Work.exit (h : Work r c s t pc) (p : Cursor c t u i)
    (sp : gpr u 4 = slotSP s 6) (rax : gpr u 0 = x) (rdx : gpr u 2 = y) :
    Exit c s u i true 6 t.external x y := by
  refine ⟨p.toSite,h.path.join p.path,h.saved,p.mem,sp,?_,rax,rdx⟩
  intro r hr off
  have all : ∀ j ∈ preserved, ∃ i : Fin 6, j = reg true i.val := by decide
  obtain ⟨i,eq⟩ := all r hr
  exact False.elim (off _ i.isLt eq)

theorem Work.result (h : Work r c s t pc) (back : Back s u (r.pointer v.2) (word v.2.length))
    (e : u.external = t.external) (rep : Rep t.external v.1)
    (data : Resident t.external r.output v.2) (size : v.2.length ≤ r.outCap) : Returns r s v :=
  ⟨u,back,e.symm ▸ h.delta,e.symm ▸ rep,e.symm ▸ data,size,e.symm ▸ h.keepZero⟩

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
