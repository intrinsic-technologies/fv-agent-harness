import Harness.Proofs.ElfLeaf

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

variable {f : Body .validate} {start : Nat} {vs : List Word}

structure HeaderAccess (f : Body .validate) : Prop where
  at206244 : LeafGuard f op206244
  at206254 : LeafGuard f op206254
  at206258 : LeafGuard f op206258
  at20626d : LeafGuard f op20626d
  at206278 : LeafGuard f op206278

  output : ∀ {j}, f.first ≤ j → Reached f.r j f.root 0x2062a7 →
    Writable (M f.r j) (R f.r j 2) 8 ∧ (R f.r j 2).toNat + 8 ≤ 0x1600000 ∧
    0x1200000 ≤ (R f.r j 2).toNat ∧ (R f.r j 2).toNat + 8 ≤ f.c.sp.toNat ∧
    (R f.r j 4).toNat + 16 ≤ (R f.r j 2).toNat

theorem segmentStore (o : Ordinary f.r)
    (h : Leaf f start [w,ret] k 0x2062a7)
    (gd : Writable (M f.r k) (R f.r k 2) 8 ∧ (R f.r k 2).toNat + 8 ≤ 0x1600000 ∧
      0x1200000 ≤ (R f.r k 2).toNat ∧ (R f.r k 2).toNat + 8 ≤ f.c.sp.toNat ∧
      (R f.r k 4).toNat + 16 ≤ (R f.r k 2).toNat) :
    Leaf f start [w,ret] (k+1) 0x2062aa := by
  obtain ⟨wr,hi,lo,top,sep⟩ := gd
  obtain ⟨dest,_,_,_,regs,fl⟩ := Trap.store64Step o h.dest 0x48 (by decide) (.base 2 .none)
    (by decide) rfl rfl 1 b2062a7 (dst := R f.r k 2) (BitVec.add_zero _) wr hi
  refine ⟨dest,h.trail.trans (trailOfFlow fl fun _ hit => Or.inl (by
    unfold Sched.localStack; omega)),?_,(regs 4).trans h.pos,
    fun j hc n4 n5 => (regs j).trans (h.regs j hc n4 n5)⟩
  have ptr : R f.r (k+1) 4 = R f.r k 4 := regs 4
  rw [ptr]
  have addr := stepUp h.words.first.toCell
  refine ⟨flowContains fl h.words.first ?_,flowContains fl h.words.rest.first ?_,True.intro⟩
  · intro i lt
    rw [small_add (by omega)]
    omega
  · intro i lt
    rw [small_add (by omega)]
    omega

theorem leaf206240 (o : Ordinary f.r) (g : HeaderAccess f)
    (a : Invocation f k 0x206240 ret) (room : Cell (M f.r k) (R f.r k 4-8)) :
    BackTo f k ret := by
  have e : Pushed f.r k f.root 0x206241 (R f.r k 4-8) (R f.r k 5) :=
    push o a.dest rfl room 0x55 (by unfold PushOpcode; decide) b206240
  have st := Nat.le_succ_of_le a.path.order
  have lo : 0x1200000 ≤ (R f.r (k+1) 4).toNat := by
    unfold Sched.R; rw [e.ptr]; exact room.lo
  have done206247 : LeafFrom f (k+1) [R f.r k 5,ret] 0x206247 (BackTo f k ret) := by
    intro j h
    exact Leaf.finish o a e h b206247 b206248
  suffices LeafFrom f (k+1) [R f.r k 5,ret] 0x206241 (BackTo f k ret) from
    this (Leaf.beginFrame a e)
  intro j h
  have h : Leaf f _ _ _ 0x206244 := h.step o op206241 rfl (fun _ => trivial) (by decide +kernel) lo
  have h : Leaf f _ _ _ 0x206247 := h.step o op206244 rfl (g.at206244 (Nat.le_trans st h.trail.order) h.dest) (by decide +kernel) lo
  exact done206247 h

theorem leaf206250 (o : Ordinary f.r) (g : HeaderAccess f)
    (a : Invocation f k 0x206250 ret) (room : Cell (M f.r k) (R f.r k 4-8)) :
    BackTo f k ret := by
  have e : Pushed f.r k f.root 0x206251 (R f.r k 4-8) (R f.r k 5) :=
    push o a.dest rfl room 0x55 (by unfold PushOpcode; decide) b206250
  have st := Nat.le_succ_of_le a.path.order
  have lo : 0x1200000 ≤ (R f.r (k+1) 4).toNat := by
    unfold Sched.R; rw [e.ptr]; exact room.lo
  have done2062ac : LeafFrom f (k+1) [R f.r k 5,ret] 0x2062ac (BackTo f k ret) := by
    intro j h
    exact Leaf.finish o a e h b2062ac b2062ad
  suffices LeafFrom f (k+1) [R f.r k 5,ret] 0x206251 (BackTo f k ret) from
    this (Leaf.beginFrame a e)
  intro j h
  have h : Leaf f _ _ _ 0x206254 := h.step o op206251 rfl (fun _ => trivial) (by decide +kernel) lo
  have h : Leaf f _ _ _ 0x206258 := h.step o op206254 rfl (g.at206254 (Nat.le_trans st h.trail.order) h.dest) (by decide +kernel) lo
  have h : Leaf f _ _ _ 0x20625c := h.step o op206258 rfl (g.at206258 (Nat.le_trans st h.trail.order) h.dest) (by decide +kernel) lo
  have h : Leaf f _ _ _ 0x206263 := h.step o op20625c rfl (fun _ => trivial) (by decide +kernel) lo
  have h : Leaf f _ _ _ 0x206266 := h.step o op206263 rfl (fun _ => trivial) (by decide +kernel) lo
  have b : Leaf f _ _ _ (if cc (stage f.r (j+5)) 7 then 0x2062ac else 0x206268) :=
    h.step o op206266 rfl (fun _ => trivial) (by decide +kernel) lo
  rcases b.cases with hit | h
  · exact done2062ac hit
  have h : Leaf f _ _ _ 0x20626b := h.step o op206268 rfl (fun _ => trivial) (by decide +kernel) lo
  have b : Leaf f _ _ _ (if cc (stage f.r (j+7)) 4 then 0x2062ac else 0x20626d) :=
    h.step o op20626b rfl (fun _ => trivial) (by decide +kernel) lo
  rcases b.cases with hit | h
  · exact done2062ac hit
  have h : Leaf f _ _ _ 0x206271 := h.step o op20626d rfl (g.at20626d (Nat.le_trans st h.trail.order) h.dest) (by decide +kernel) lo
  have b : Leaf f _ _ _ (if cc (stage f.r (j+9)) 2 then 0x2062ac else 0x206273) :=
    h.step o op206271 rfl (fun _ => trivial) (by decide +kernel) lo
  rcases b.cases with hit | h
  · exact done2062ac hit
  have h : Leaf f _ _ _ 0x206276 := h.step o op206273 rfl (fun _ => trivial) (by decide +kernel) lo
  have b : Leaf f _ _ _ (if cc (stage f.r (j+11)) 7 then 0x2062ac else 0x206278) :=
    h.step o op206276 rfl (fun _ => trivial) (by decide +kernel) lo
  rcases b.cases with hit | h
  · exact done2062ac hit
  have h : Leaf f _ _ _ 0x20627c := h.step o op206278 rfl (g.at206278 (Nat.le_trans st h.trail.order) h.dest) (by decide +kernel) lo
  have h : Leaf f _ _ _ 0x206286 := h.step o op20627c rfl (fun _ => trivial) (by decide +kernel) lo
  have h : Leaf f _ _ _ 0x206289 := h.step o op206286 rfl (fun _ => trivial) (by decide +kernel) lo
  have h : Leaf f _ _ _ 0x206290 := h.step o op206289 rfl (fun _ => trivial) (by decide +kernel) lo
  have b : Leaf f _ _ _ (if cc (stage f.r (j+16)) 2 then 0x2062ac else 0x206292) :=
    h.step o op206290 rfl (fun _ => trivial) (by decide +kernel) lo
  rcases b.cases with hit | h
  · exact done2062ac hit
  have h : Leaf f _ _ _ 0x20629c := h.step o op206292 rfl (fun _ => trivial) (by decide +kernel) lo
  have h : Leaf f _ _ _ 0x20629f := h.step o op20629c rfl (fun _ => trivial) (by decide +kernel) lo
  have h : Leaf f _ _ _ 0x2062a2 := h.step o op20629f rfl (fun _ => trivial) (by decide +kernel) lo
  have b : Leaf f _ _ _ (if cc (stage f.r (j+20)) 7 then 0x2062ac else 0x2062a4) :=
    h.step o op2062a2 rfl (fun _ => trivial) (by decide +kernel) lo
  rcases b.cases with hit | h
  · exact done2062ac hit
  have h : Leaf f _ _ _ 0x2062a7 := h.step o op2062a4 rfl (fun _ => trivial) (by decide +kernel) lo
  have h := segmentStore o h (g.output (Nat.le_trans st h.trail.order) h.dest)
  have h : Leaf f _ _ _ 0x2062ac := h.step o op2062aa rfl (fun _ => trivial) (by decide +kernel) lo
  exact done2062ac h

end JobChannel.HTTPS.Agent.Low.ElfExec
