import Harness.Proofs.HighDocEntry
import Harness.Proofs.HighDocMemberSpec
import Harness.Proofs.HighDocSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport (CertWalk SafeReturn)
open Doc
section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ]
    {s t u : X86.State σ} {raw xs : Bytes} {i j : Nat}

open _root_.JobChannel.Harness.Tools (ws)

variable {book : Archive} {key tail : Bytes} {f : Parent} {fs : List Parent}

private theorem waiting (p : Doc.Begin s t raw.length i j (fs.length+1) xs)
    (sh : Doc.Shell s raw t.external book i j fs.length f)
    (family : Family raw f.kind f.start f.kids j (64-(fs.length+1)))
    (prev : Doc.Waiting s raw t.external book f.index f.start f.key fs)
    (pos : Doc.Position raw j xs)
    (eq : nextKey raw.length xs (f::fs) = some (key,tail))
    (ch : Changed t.external u.external (Member.Writes s i j))
    (core : Doc.Core s u 0x3335 raw.length (raw.length-tail.length) tail)
    (nm : f.kind = 1 → Doc.Name u.external (raw.length-tail.length) i key)
    (walk : CertWalk s u) :
    Checked.BeginResult s raw book i (f::fs) (some (key,tail)) := by
  obtain ⟨le,after,next⟩ := family.prepare sh.kind pos eq
  have := p.cursor.fit
  have := p.high
  have := p.more
  have := sh.lt
  have := family.le
  have keep := Doc.Keep.member p.args p.high (j := j) (by omega) (Nat.le_refl j) (fs.length+1)
  refine ⟨after,u,p.atom core ch,?_,walk⟩
  rw [Doc.Waiting]
  exact ⟨sh.move p.args p.high (by omega) (by omega) family.le ch keep le (fun _ _ => rfl),
    next,nm,prev.move p.args (by omega) (by omega) (by omega) ch
      (keep.shrink sh.lt family.le (by omega)) (fun _ _ => rfl)⟩

private theorem root (p : Doc.Begin s t raw.length i 0 0 xs)
    (one : i = 1) (pos : Doc.Position raw 0 xs)
    (q : Doc.Core s u 0x31cd raw.length (skip 0 xs) (ws xs))
    (ch : Changed t.external u.external (Moved s)) (dep : gpr u 7 = 0) [Separate σ]
    (walk : CertWalk s u) :
    Checked.BeginResult s raw book i [] (nextKey raw.length xs []) := by
  obtain ⟨v,h,mem,wv⟩ := Checked.noParent q dep walk
  obtain ⟨_,atEnd,post,w⟩ := skipIntro pos
  have diff : Changed t.external v.external (Member.Writes s i 0) := by
    rw [mem]; exact ch.widen (fun _ l => .inr (.inr (.inr (.inl l))))
  rw [nextKey,Checked.BeginResult,← atEnd]
  exact ⟨post,v,p.atom h diff,⟨one,rfl,by
    simpa only [slice,List.drop_zero,Nat.sub_zero] using w⟩,wv⟩

variable [Separate σ] [StackModel σ]

theorem preparePending (member : HighMember) (ro : Constants s.external)
    (p : Doc.Begin s t raw.length i j fs.length xs) (pos : Doc.Position raw j xs)
    (h : Doc.Pending s raw t.external book i j fs)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    Checked.BeginResult s raw book i fs (nextKey raw.length xs fs) := by
  obtain ⟨a,pa,delta,dep,wa⟩ := Checked.prepare ro p walk
  cases fs with
  | nil =>
    obtain ⟨one,rfl⟩ := h
    exact root p one pos pa delta dep wa
  | cons f fs =>
    rw [Doc.Pending] at h
    obtain ⟨sh,family,prev⟩ := h
    have lt := sh.lt
    have hi := p.high
    have more := p.more
    rw [List.length_cons] at more
    have fit : j ≤ 4194304 := by have := p.cursor.fit; omega
    have bound : fs.length < 64 := by omega
    have size : f.kind < 32 := by have := sh.kind; omega
    obtain ⟨le,atEnd,skipped,_⟩ := skipIntro pos
    have moved := Doc.Keep.moved p.args i j (fs.length+1) (by omega) fit
    have live : Doc.Shell s raw a.external book i (skip j xs) fs.length f :=
      sh.move p.args hi fit bound family.le delta moved le (fun _ _ => rfl)
    obtain ⟨b,pb,top,mem,wb⟩ := Checked.parent pa dep bound live.top (by omega) live.data.tag size wa
    have start : Changed t.external b.external (Member.Writes s i j) := by
      rw [mem]; exact delta.widen (fun _ q => .inr (.inr (.inr (.inl q))))
    by_cases obj : f.kind = 1
    · rw [ite_eq_left obj] at pb
      obtain ⟨fixed,row,_⟩ := p.memberFrame start
      have input : Member.Start s b raw.length i (skip j xs) f.index (ws xs) (f.kids.map Kid.key) :=
        ⟨pb,ro,fixed,row,top,live.low,live.lt,hi,mem.symm ▸ live.kids.previous obj,skipped.valid⟩
      have parse := member input safe wb
      rw [nextKey,ite_eq_left obj]
      cases eq : Member.parse raw.length (f.kids.map Kid.key) (ws xs) with
      | none =>
        rw [eq] at parse
        exact parse
      | some pair =>
        obtain ⟨key,tail⟩ := pair
        rw [eq] at parse
        obtain ⟨v,result,wv⟩ := parse
        have ch := start.trans (result.diff.widen (memberAdvance le s))
        exact waiting p sh family prev pos (by rw [nextKey,ite_eq_left obj,eq]) ch
          result.toCore (fun _ => result.name) wv
    · rw [ite_eq_right obj,atEnd] at pb
      rw [nextKey,ite_eq_right obj]
      exact waiting p sh family prev pos (by rw [nextKey,ite_eq_right obj]) start pb
        (fun bad => (obj bad).elim) wb

end

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
