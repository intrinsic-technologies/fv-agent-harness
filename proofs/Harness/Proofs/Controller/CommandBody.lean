import Harness.Proofs.Controller.CommandResume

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

def argPtr (pos : Nat) (call : Harness.Call) := bump replyAddr (atBody pos (.call call))

variable [Separate σ] [StackModel σ] [UniqueCells σ]

theorem argumentOffer (p : At img s 0x35a driveSP) (f : Program img ed)
    (q : Index s n turn idx) (h : CommandAt s idx pos seen call) (ok : gpr s 0 = 0) :
    ∃ t a, Offer img s t a 0x380 0x385 .command (argPtr pos call) call.args ∧
      Index t n turn idx ∧ CommandAt t idx pos seen call := by
  obtain ⟨u,pu,tu,mu,ku,_,_⟩ := afterHeader p f false ok
  obtain ⟨v,pv,ev⟩ := at36a (pu.start f.writers.drive)
  have bp : gpr v 5 = mainBP := by rw [ev]; exact ku.bp.trans q.bp
  obtain ⟨b,pb,eb⟩ := at371 pv (by rw [bp,nextLoc]; exact (pu.read pv
    (by rw [ev]; rfl)).last.space.stack.read _ _)
  rw [bp,nextLoc,pv.mem,mu,h.offset] at eb
  obtain ⟨c,pc,ec⟩ := at375 pb
  obtain ⟨d,pd,ed⟩ := at378 pc
  obtain ⟨t,pt,et⟩ := at37d pd
  have path := pu.read pt (by rw [et,ed,ec,eb,ev]; rfl)
  have frame := path.last.frame 2
  obtain ⟨a,pa,go⟩ := invoke380 f.writers.drive frame
  have route := (tu.join path.route).join (CheckedTravel.step frame.rip go.checked)
  have all := ((((ku.write ev).write eb).write ec).write ed).write et
  have same := pt.mem.trans mu
  have m := Scratch.still same
  refine ⟨t,a,⟨path.last,route,m,
    invoke f.transfer frame pa go (by decide) (by unfold TrapPc; decide) ?_ ?_⟩,
    m.fixed q all,h.move m all (by rw [same])⟩
  · refine ⟨?_,?_,?_,h.small⟩
    · rw [dword,et,ed]; rfl
    · rw [et,ed,ec,eb,ev]; exact BitVec.add_comm _ _
    · have len : dword d 15 = word32 call.args.length := by
        have val : gpr d 15 = word call.args.length := by
          rw [ed,ec,eb,ev]; exact (ku 15 (by decide)).trans h.length
        rw [dword,val,shrink32 h.small]
      rw [dword,et,len]
      exact low32 _
  · intro _
    rw [same,path.last.depth]
    have high : (argPtr pos call).toNat + call.args.length ≤ seenAddr.toNat+0x3450a0 :=
      (InData.reply h.bound).high
    have below : seenAddr.toNat+0x3450a0+16 ≤ driveSP.toNat := by decide
    exact ⟨h.row.record.bytes,by omega⟩

end Dispatch

end JobChannel.Controller
