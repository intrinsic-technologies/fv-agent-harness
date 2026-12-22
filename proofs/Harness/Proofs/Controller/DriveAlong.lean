import Harness.Proofs.Controller.DriveAppend

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace Writing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}

structure At (img : ByteArray) (s : X86.State σ) (i : Nat) (sp : Word) : Prop where
  point : Placed img s i
  space : Storage s
  depth : stackPtr s = sp

def upper (sp : Word) := sp.toNat + if sp = driveSP then 24 else if sp = recordSP then 0 else 8

structure Along (img : ByteArray) (s t : X86.State σ) (j : Nat) (sp : Word) : Prop where
  last : At img t j sp
  route : CheckedTravel s t
  delta : Delta s t (upper sp)

theorem At.frame (p : At img s i sp) (n : Nat)
    (lo : 0x103fef000 + 8*n ≤ sp.toNat := by decide)
    (hi : sp.toNat ≤ 0x103ff0000 := by decide) : FrameAt img s i n [] :=
  ⟨p.point,⟨by rw [p.depth]; exact p.space.stack.lower _ _ lo hi,trivial⟩⟩

theorem At.start (p : At img s i sp) (f : code.found img) :
    Compiled.Cursor code s s i := (Compiled.start (p.point.site f))

theorem At.back (p : At img s i sp) (r : Back img s t j) : Along img s t j sp := by
  have h := r.delta
  rw [p.depth] at h
  exact ⟨⟨r.point,p.space.move h.change,r.sp.trans p.depth⟩,r.route,h.widen (Nat.le_add_right ..)⟩

theorem At.read [PureCode code] (p : At img s i sp) (c : Compiled.Cursor code s t j)
    (same : gpr t 4 = gpr s 4) : Along img s t j sp :=
  ⟨⟨p.point.advance c,p.space.move (Binary.Change.still (lo := 0) (hi := 0) c.mem),
    same.trans p.depth⟩,.path c.encoded,.still c.mem⟩

theorem At.same [PureCode code] (p : At img s i sp) (c : Compiled.Cursor code s t j)
    (same : gpr t = gpr s) : Along img s t j sp :=
  p.read c (by rw [same])

theorem Along.join (p : Along img s t i sp) (q : Along img t u j sp) :
    Along img s u j sp := ⟨q.last,p.route.join q.route,p.delta.then q.delta⟩

theorem Along.extend [PureCode code] (p : Along img s t i sp) (c : Compiled.Cursor code t u j)
    (same : gpr u 4 = gpr t 4) : Along img s u j sp := p.join (p.last.read c same)

variable [Separate σ]

theorem At.stored (p : At img s i sp) (m : Delta s t (upper sp))
    (r : ReadyToStep t) (ip : t.RIP = pcAt j) (same : gpr t = gpr s) (st : Compiled.Step s t)
    (inside : internal (pcAt i).toNat := by decide) : Along img s t j sp :=
  ⟨⟨p.point.modified m.change (by decide) r ip,p.space.move m.change,
    by change gpr t 4 = _; rw [same]; exact p.depth⟩,.step p.point.rip st inside,m⟩

end Writing

end JobChannel.Controller
