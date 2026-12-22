import Harness.Proofs.ServiceHistoryLocal
import Harness.Proofs.ServiceHistoryStringField
import Harness.Proofs.ServiceHistoryQuote

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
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
open _root_.JobChannel.Harness
variable {proj body tail : Bytes}
variable {dest end_ : Nat} {p : Word} {out : Option Bytes} {raw : Bytes}

def ParseWrites (s t : X86.State σ) (j : Nat) :=
  Below t 128 j ∨ Span (cur s) 12 j

structure ParsedAt (s t u : X86.State σ) (pc end_ : Nat) (out : Option Bytes) : Prop
    extends Guarded .send code s u pc where
  call : CallResult code t u pc (ParseWrites s t)
  result : gpr u 0 = Eat.verdict out
  view : ReturnedView u.external (cur s) end_ out

theorem parsed (h : Guarded .send code s t pc) (w : Pushed t a dest (pcAt j))
    (d : Delta t.external a.external (Below t 8)) (loc : gpr t 7 = cur s)
    (exec : Result a end_ out) : ∃ u, ParsedAt s t u j end_ out := by
  obtain ⟨u,done⟩ := exec
  have offset := (w.keep 7 (by decide)).trans loc
  have push := h.room.push (by decide)
  have above := congrArg BitVec.toNat w.sp
  have pos := curPos h.toWork
  have ts : (stackPtr t).toNat = (stackPtr s).toNat - 120 := h.region
  have depth : Space s 320 := h.space
  unfold Space at depth
  have mem : Delta t.external u.external (ParseWrites s t) := by
    refine (d.widen (by unfold ParseWrites Below; intros; left; omega)).trans ?_
    exact done.delta.widen (by unfold Writes ParseWrites Below Span; rw [offset]; intros; omega)
  have call : CallResult code t u j (ParseWrites s t) := by
    refine ⟨⟨done.back.ready,?_,h.wide,(mem.live h.saved.live).code h.pin⟩,
      (walk_one w.step).join done.back.path,mem,?_,?_⟩
    · rw [done.back.rip]; change memLoad a.external (stackPtr a) 64 = _
      rw [w.sp,w.slot]
    · rw [done.back.sp,w.sp,pushAddr,BitVec.sub_add_cancel]
    intro i hi
    have ns := (show ∀ e ∈ preserved, e ≠ 4 by decide) i hi
    rw [done.back.saved i hi,w.keep i (by simpa using ns)]
  have work := h.toWork.call call (by
    intro i owned; left
    change (stackPtr s).toNat - 320 ≤ i ∧ i < (stackPtr s).toNat - 48
    unfold ParseWrites Below Span at owned
    omega) (mem.zeroWord (by unfold Free ParseWrites Below Span; intros; omega))
  refine ⟨u,h.later work mem ?_,call,done.back.value,?_⟩
  · unfold Free ParseWrites Below Span; intros; omega
  rw [← offset]; exact done.view

variable [Separate σ]

theorem parserArgs (h : Guarded .send code s t pc) (w : Pushed t a dest (pcAt j))
    (ro : Constants s.external) (target : (pcAt j).toNat < 0x100100000)
    (v : View t.external (cur s) p xs) (loc : gpr t 7 = cur s) :
    ParserArgs a p xs := by
  have offset := (w.keep 7 (by decide)).trans loc
  have push := h.room.push (by decide)
  have above := congrArg BitVec.toNat w.sp
  have pos := curPos h.toWork
  have ts : (stackPtr t).toNat = (stackPtr s).toNat - 120 := h.region
  have depth : Space s 320 := h.space
  unfold Space at depth
  have d := callDelta w h.room (by decide)
  refine ⟨callStart w (h.free 136) h.saved.live (h.limit j target),?_,?_,?_,?_⟩
  · unfold Space; omega
  · rw [offset]; exact v.below d (h.free 8) (by omega)
  · rw [offset]; omega
  exact (h.constants ro).move d (by unfold Below; intros; omega)

variable [StackModel σ]

theorem callQuote (h : Guarded .send code s t pc)
    (push : DataWritable t (pushAddr t) 8 → ∃ u, Pushed t u 0x2f5a (pcAt j))
    (ro : Constants s.external) (v : View t.external (cur s) p xs)
    (loc : gpr t 7 = cur s) (src : Buffer t.external (gpr t 6) raw)
    (lim : (gpr t 6).toNat + raw.length ≤ 0x1008a7744) (len : dword t 2 = word32 raw.length)
    (target : (pcAt j).toNat < 0x100100000 := by decide) :
    ∃ u, ParsedAt s t u j (p.toNat + xs.length) (eat xs (quoted raw)) := by
  obtain ⟨a,w⟩ := push h.push
  have args := parserArgs h w ro target v loc
  have site : Binary.Site Quote.code a 0x2f5a :=
    ⟨w.ready,w.rip,h.wide,args.start.layout.code Quote.found⟩
  have d := callDelta w h.room (by decide)
  have space := h.room
  unfold Space at space
  apply parsed h w d loc
  exact Quote.quoted_ret site args (by rw [w.keep 6 (by decide)]; exact lim)
    (by rw [w.keep 6 (by decide)]; exact src.move d (by unfold Below; intros; omega))
    (by rw [dword,w.keep 2 (by decide)]; exact len)

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
