import Harness.Proofs.Controller.CommandFields
import Harness.Proofs.Controller.DispatchSession
import Harness.Proofs.Controller.CommandWriteSites
import Harness.Proofs.Controller.DispatchCalls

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

namespace Dispatch
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}
variable {idx seen size : Nat} {tool : Harness.Tool} {out gap : Bytes}
variable {cnt turn before current num : Nat} {args extra prior history : Bytes}
  {batch todo xs : List Harness.Item} {records : List Harness.Record}
  {k1 k2 : List Bytes} {rc : Word}

open Writing
variable {pipe : Harness.Pipe} {signals : List Signal} {stop mid : Stop σ}
  {entryPc returnPc' : Nat} {stream : Bytes} {outcome : Harness.Transfer}
  {caller copy other : X86.State σ}

open Parsing

structure Program (img : ByteArray) (ed : Edition) : Prop extends Driver img ed where
  transfer : CoreTransfer.installed img

structure Offer (img : ByteArray) (s caller a : X86.State σ) (i j : Nat)
    (pipe : Harness.Pipe) (x : Word) (data : Bytes) : Prop where
  atCall : At img caller i driveSP
  route : CheckedTravel s a
  memory : Scratch s caller
  inv : Invocation img caller a i j [] pipe x data

theorem Offer.only (h : Offer img s caller a i j pipe x data) (go : Travel s t)
    (outside : ¬ Ordinary t) : t = a :=
  go.unique h.route.forget outside (by rw [Ordinary,h.inv.enter.rip]; decide)

theorem Scratch.fixed (m : Scratch s t) (q : Index s n turn idx) (h : Fixed s t) :
    Index t n turn idx := m.index q h.bp (h 3 (by decide)) (h 14 (by decide))

theorem CommandAt.move (r : CommandAt s idx pos seen call) (m : Scratch s t)
    (h : Fixed s t) (saved : memLoad t.external savedNext 64 = memLoad s.external savedNext 64) :
    CommandAt t idx pos seen call :=
  ⟨m.entry r.row,saved.trans r.offset,(h 15 (by decide)).trans r.length,
    (h 12 (by decide)).trans r.size⟩

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem CommandAt.small (r : CommandAt s idx pos seen call) : call.args.length < 2^32 :=
  sizeLimit (Nat.le_trans (Nat.le_add_left _ _) r.bound)

variable [Separate σ] [StackModel σ] [UniqueCells σ]

theorem headerOffer (p : At img s 0x310 driveSP) (f : Program img ed)
    (q : Index s n turn idx) (h : Entry s idx pos seen (.call call))
    (choose : Chosen s idx (.call call)) :
    ∃ t a, Offer img s t a 0x355 0x35a .command headerAddr call.frame.header ∧
      Index t n turn idx ∧ CommandAt t idx pos seen call := by
  obtain ⟨u,pu,tu,mu,qu,r,tag⟩ := commandFields p f.writers q h choose
  obtain ⟨v,pv,tv,kv,ch,head⟩ := tagAndLength (call := call) pu f.writers tag r.length r.small
  obtain ⟨b,pb,eb⟩ := at344 (pv.start f.writers.drive)
  obtain ⟨c,pc,ec⟩ := at349 pb
  obtain ⟨t,pt,et⟩ := at350 pc
  have path := pv.read pt (by rw [et,ec,eb]; rfl)
  have frame := path.last.frame 2
  obtain ⟨a,pa,go⟩ := invoke355 f.writers.drive frame
  have route := (((tu.join tv).join path.route).join (CheckedTravel.step frame.rip go.checked))
  have keep : Fixed u v := fun reg ok =>
    kv reg ((show ∀ j ∈ preserved, j ∉ ([0,1,2] : List Reg) by decide) reg ok)
  have all := ((keep.write eb).write ec).write et
  have m := (Scratch.io ch).join (.still pt.mem)
  refine ⟨t,a,⟨path.last,route,mu.join m,
    invoke f.transfer frame pa go (by decide) (by unfold TrapPc; decide) ?_ ?_⟩,
    m.fixed qu all,r.move m all (by rw [pt.mem]; exact upperLoad ch)⟩
  · refine ⟨?_,?_,?_,(by decide : 5 < 2^32)⟩
    · rw [dword,et,ec,eb]; rfl
    · rw [et,ec]; rfl
    · rw [dword,et]; rfl
  · intro _
    rw [pt.mem,path.last.depth]
    exact ⟨head,(by decide : headerEnd + 16 ≤ driveSP.toNat)⟩

end Dispatch

end JobChannel.Controller
