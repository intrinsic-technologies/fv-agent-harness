import Harness.Proofs.HighTextFrame
import Harness.Proofs.HighTextSpec
import Harness.Proofs.ProcessHighDeliverOps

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
variable {p : Word} {pat : Bytes} {r : Option Bytes} {pc : Nat}

open Transport (CertCursor CertWalk CertStep SafeReturn)
variable {stop : Nat}

def EatContract (σ : Type) [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] : Prop :=
  ∀ {s : X86.State σ} {p : Word} {xs pat : Bytes},
    Binary.Site Eat.code s 0x2a1a → Eat.Args s p xs pat → SafeReturn (stackTop s) →
    ∃ t, Eat.Done s t p xs pat (eat xs pat) ∧ CertWalk s t

variable [Separate σ]

theorem certEatCall (ok : EatContract σ) (w : CertPush s t 0x2a1a (pcAt j)) (pin : c.found image)
    (wide : 0x100100000 ≤ memoryLimit σ) (target : (pcAt j).toNat < memoryLimit σ)
    (l : Layout s.external) (room : Space s 136) (cur : View s.external (gpr s 7) p xs)
    (above : (stackPtr s).toNat ≤ (gpr s 7).toNat)
    (data : Buffer s.external (gpr s 6) pat)
    (free : ∀ k, (gpr s 6).toNat ≤ k → k < (gpr s 6).toNat + pat.length → ¬ Below s 64 k)
    (small : pat.length < 2^32) (len : dword s 2 = word32 pat.length)
    (safe : SafeReturn (pcAt j) := by decide) :
    ∃ u, Ate c s u j p xs pat (eat xs pat) ∧ CertWalk s u := by
  have f := room.push (by decide)
  have sp := congrArg BitVec.toNat w.sp
  have d := callDelta w.toPushed room (by decide)
  have start := callStart w.toPushed room l target
  have loc := w.keep 7 (by decide)
  unfold Space at room
  have args : Eat.Args t p xs pat := by
    refine ⟨start,?_,?_,?_,?_,small,?_⟩
    · rw [loc]; exact cur.below d (by unfold Space; omega) above
    · rw [loc]; omega
    · rw [w.keep 6 (by decide)]
      exact data.move d (by intro k a b; have := free k a b; unfold Below at *; omega)
    · rw [w.keep 6 (by decide)]
      intro k a b; have := free k a b; unfold Below at *; omega
    · rw [dword,w.keep 2 (by decide)]; exact len
  have top : stackTop t = pcAt j := by
    change memLoad t.external (stackPtr t) 64 = _
    rw [w.sp,w.slot]
  obtain ⟨u,h,walk⟩ := ok ⟨w.ready,w.rip,wide,start.layout.code Eat.found⟩ args
    (by rw [top]; exact safe)
  have delta : Delta s.external u.external (EatWrites s) :=
    (d.widen (by unfold EatWrites Below; intros; left; omega)).trans
      (h.delta.widen (by unfold Eat.Writes EatWrites Below Span; rw [loc]; intros; omega))
  refine ⟨u,⟨⟨⟨h.back.ready,?_,wide,(delta.live l).code pin⟩,
    (walk_one w.step).join h.back.path,delta,?_,?_⟩,h.back.value,?_⟩,.cons w.cert walk⟩
  · rw [h.back.rip]; change memLoad t.external (stackPtr t) 64 = _
    rw [w.sp,w.slot]
  · rw [h.back.sp,w.sp,pushAddr,BitVec.sub_add_cancel]
  · intro r hr
    have ns := (show ∀ e ∈ preserved, e ≠ 4 by decide) r hr
    rw [h.back.saved r hr,w.keep r (by simpa using ns)]
  · rw [← loc]; exact h.view

private theorem compareWalk (ok : EatContract σ) (h : Active c s t pc) (pin : c.found image)
    (target : (pcAt j).toNat < memoryLimit σ)
    (invoke : DataWritable t (pushAddr t) 8 → ∃ u, CertPush t u 0x2a1a (pcAt j))
    (cur : View t.external (gpr s 7) p xs) (loc : gpr t 7 = gpr s 7)
    (data : Buffer t.external (gpr t 6) pat)
    (free : ∀ k, (gpr t 6).toNat ≤ k → k < (gpr t 6).toNat + pat.length → ¬ Below t 64 k)
    (small : pat.length < 2^32) (len : dword t 2 = word32 pat.length)
    (safe : SafeReturn (pcAt j)) :
    ∃ u, Matched c s t u j p xs pat (eat xs pat) ∧ CertWalk t u := by
  obtain ⟨a,w⟩ := invoke h.room
  have sp := h.region
  have space := h.space
  have above := h.above
  unfold Space at space
  obtain ⟨u,k,walk⟩ := certEatCall ok w pin h.wide target h.saved.live h.free
    (by rw [loc]; exact cur) (by rw [loc]; omega) data free small len safe
  have delta := k.delta
  unfold EatWrites at delta
  rw [loc] at delta
  refine ⟨u,⟨⟨k.toSite,h.path.join k.path,h.saved.later delta (by decide) ?_,
    h.delta.trans (delta.widen ?_),k.sp.trans h.sp,h.above,h.stack,h.space,h.ro⟩,
    k.saved,k.value,by rw [← loc]; exact k.view,delta⟩,walk⟩
  · unfold Below Span; intros; omega
  · unfold Writes Below Span; intros; omega

theorem literalWalk (ok : EatContract σ) (h : Active c s t pc) (pin : c.found image)
    (target : (pcAt j).toNat < memoryLimit σ)
    (invoke : DataWritable t (pushAddr t) 8 → ∃ u, Pushed t u 0x2a1a (pcAt j) ∧ CertStep t u)
    (cur : View t.external (gpr s 7) p xs) (loc : gpr t 7 = gpr s 7)
    (raw : RoSlice n pat) (ptr : gpr t 6 = pcAt n) (len : dword t 2 = word32 pat.length)
    (safe : SafeReturn (pcAt j)) :
    ∃ u, Matched c s t u j p xs pat (eat xs pat) ∧ CertWalk t u := by
  have hi := raw.2.1
  have sp := h.free
  unfold Space at sp
  refine compareWalk ok h pin target ?_ cur loc ?_ ?_ (by omega) len safe
  · intro room
    obtain ⟨a,w,step⟩ := invoke room
    exact ⟨a,w,step⟩
  · rw [ptr]; exact h.constants.buffer raw
  · have addr' : (pcAt n).toNat = 0x100000000 + n :=
      addr entry n (by change 0x100000000 + _ < _; omega)
    rw [ptr]; unfold Below; intros; omega

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
