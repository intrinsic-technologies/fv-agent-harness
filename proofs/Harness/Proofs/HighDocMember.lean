import Harness.Proofs.HighDocMemberKey
import Harness.Proofs.HighDocMemberCompare
import Harness.Proofs.HighDocMemberColon
import Harness.Proofs.HighDocMemberSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.MemberWalk
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport (CertCursor CertWalk SafeReturn)
open Doc
open Doc.Member
open _root_.JobChannel.Harness.Tools (ws whitespace)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ]
    {s t u : X86.State σ} {n i j k parent idx fuel : Nat} {xs key tail rest name : Bytes}
    {names : List Bytes}

def MemberExit (s t : X86.State σ) (n i j : Nat) : Option (Bytes × Bytes) → Prop
  | none => ∃ u, ReplyDone s u [] ∧ CertWalk s u
  | some (key,tail) => ∃ u, Doc.Member.Finish s t u n i j key tail ∧ CertWalk s u

theorem publish [Separate σ] [StackModel σ] (exit : HighEpilogue)
    (p : Doc.Track s u t.external 0x3282 (Doc.Member.Setup s j))
    (ro : Constants s.external) (ptr : gpr u 10 = values)
    (offset : memLoad u.external (frameAt s 64) 64 = BitVec.ofNat 64 (j+1))
    (lo : 0 < i) (hi : i ≤ 65536) (data : Doc.Member.Content s u.external n i j k key tail)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s u) :
    MemberExit s t n i j (match ws tail with | 58::xs => some (key,ws xs) | _ => none) := by
  obtain ⟨a,ha,ga⟩ := x3282 (CertCursor.start (p.site memberFound)) (p.read 48 8 (by decide) (by decide))
  obtain ⟨b,hb,gb⟩ := x3286 ha
  have pb := p.later hb.toCursor (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  obtain ⟨c,hc,gc⟩ := x328a hb (pb.read 64 8 (by decide) (by decide))
  have pc := p.later hc.toCursor (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  have index : gpr a 0 = BitVec.ofNat 64 i := by
    rw [ga,setReg,ite_eq_left rfl,p.address 48,data.row]
  have atRow : gpr c 10 + (gpr c 0 <<< (2 : Nat)) + 8 = cell i 8 := by
    rw [gc,setReg,ite_eq_right (by decide),setReg,ite_eq_right (by decide),gb,
      setReg,ite_eq_right (by decide),setReg,ite_eq_left rfl,index,
      show BitVec.ofNat 64 i + (BitVec.ofNat 64 i <<< (2 : Nat)) + 0 = rowIndex i from rowAddress i,ga,
      setReg,ite_eq_right (by decide),ptr]
    rfl
  have value : dword c 1 = BitVec.ofNat 32 (j+1) := by
    rw [dword,gc,setReg,ite_eq_left rfl,pb.address 64,hb.mem,offset,u32_narrow]
  obtain ⟨d,w⟩ := x328e (pc.site memberFound) (by
    rw [atRow]; exact pc.loaded.write (cell_area hi (by decide)))
  obtain ⟨pd,self⟩ := (Doc.Track.init pc.toInReply (SpanAt (cell i 8) 4)).setField
    w.toPutBlock atRow lo hi (by decide) (fun _ h => h)
  have base := cell_nat hi (k := 8) (by decide)
  have content := data.keep p.args (by
    rw [← hc.mem]
    exact pd.diff.widen (by unfold Doc.Member.During SpanAt; intros; omega))
  obtain ⟨e,he,ge⟩ := x3293 (CertCursor.start (pd.site memberFound)) (pd.read 88 8 (by decide) (by decide))
  have pe := pd.later he.toCursor (by rw [ge]; rfl) (by rw [ge]; rfl) (by rw [ge]; rfl)
  obtain ⟨f,hf,gf⟩ := x3297 he (pe.read 80 8 (by decide) (by decide))
  have pf := pd.later hf.toCursor (by rw [gf,ge]; rfl) (by rw [gf,ge]; rfl) (by rw [gf,ge]; rfl)
  have scan : Doc.Scan s f k tail := by
    refine ⟨by rw [content.len]; exact content.bound,by rw [hf.mem]; exact content.src,?_,?_,
      by rw [hf.mem]; exact content.ptr⟩
    · rw [gf,setReg,ite_eq_right (by decide),ge,setReg,ite_eq_left rfl,pd.address 88]
      exact content.ptr
    · rw [gf,setReg,ite_eq_left rfl,pe.address 80,he.mem,content.last,content.len]
  have rows : gpr f 10 = values := by rw [gf,ge,w.regs,gc,gb,ga]; exact ptr
  have slots : Doc.Member.Slots s f.external n := by rw [hf.mem]; exact content.slots
  have wf := ((walk.join hc.cert).join (.one w.cert)).join hf.cert
  have result := MemberWalk.colon exit ro pf.toInReply scan rows slots content.len safe wf
  have len := ws_len tail
  cases eq : ws tail with
  | nil => rw [eq] at result; exact result
  | cons z xs =>
    rw [eq] at result len
    by_cases yes : z = 58
    · subst z
      obtain ⟨v,core,ch,wv⟩ := result
      have named : Doc.Name f.external k i key := by
        rw [hf.mem]
        exact ⟨j+1,content.low,self.trans value,content.word⟩
      have first := pc.diff.widen (setupWrites (i := i) s)
      have store : Changed c.external f.external (Doc.Member.Writes s i j) :=
        pf.diff.widen (fun _ h => .inr (.inr (.inr (.inr (.inr (.inl h))))))
      have last := ch.widen (Q := Doc.Member.Writes s i j) (fun _ h => .inr (.inr (.inr (.inl h))))
      have := content.len
      have := content.bound
      refine ⟨v,⟨core,(first.trans store).trans last,named.move hi (by omega) ch ?_ ?_⟩,wv⟩
      · have := p.args.localNat 88 (by decide)
        have := p.args.depth
        unfold Moved pos SpanAt
        intros; omega
      · have := ws_len xs
        rw [List.length_cons] at len
        omega
    · split at result
      · rename_i bad
        exact False.elim (yes (List.cons.inj bad).1)
      split
      · rename_i bad
        exact False.elim (yes (List.cons.inj bad).1)
      exact result

omit [Bindings] in
private theorem parsedSome (h : quoteResult n xs = some (key,rest)) :
    Doc.Member.parse n names xs =
      if names.length < 128 ∧ key ∉ names then
        (match rest with | 58::tail => some (key,ws tail) | _ => none)
      else none := by
  unfold Doc.Member.parse
  rw [h]
  dsimp only [guard,Option.bind_eq_bind,Option.bind,Option.pure_def]
  by_cases ok : names.length < 128 ∧ key ∉ names
  · rw [ite_eq_left ok,ite_eq_left ok]; rfl
  · rw [ite_eq_right ok,ite_eq_right ok]; rfl

theorem run [Separate σ] [StackModel σ] (exit : HighEpilogue) (call : HighQuoteCall)
    (invokeCmp : HighStrcmpInvoke) (cmp : Transport.HighStrcmp)
    (p : Doc.Member.Start s t n i j parent xs names) (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    MemberExit s t n i j (Doc.Member.parse n names xs) := by
  have read := readKey exit call p safe walk
  cases quote : quoteResult n xs with
  | none =>
    rw [quote] at read
    simp only [Doc.Member.parse,quote]
    exact read
  | some pair =>
    obtain ⟨key,rest⟩ := pair
    rw [quote] at read
    obtain ⟨a,ha,wa⟩ := read
    have := p.less
    have := p.bound
    have := p.lower
    obtain ⟨u,h,wu⟩ := indexKey ha (by omega) wa
    have fit := p.cursor.fit
    have prior := (priorKeep p.prior p.args h.diff p.bound (by omega)).1
    have result := scanKeys exit invokeCmp cmp h p.constants p.bound prior safe wu
    rw [parsedSome quote]
    split
    next passed =>
      rw [ite_eq_left passed] at result
      obtain ⟨v,path,ptr,d,wv⟩ := result
      have all : Doc.Track s v t.external 0x3282 (Doc.Member.Setup s j) :=
        ⟨path,h.diff.trans (d.widen (fun _ q => .inl q))⟩
      have offset : memLoad v.external (frameAt s 64) 64 = BitVec.ofNat 64 (j+1) := by
        have := p.args.localNat 64 (by decide)
        have := p.args.room.2
        have := p.args.depth
        rw [d.load _ _ (by omega) (by unfold Doc.Member.Spill; intros; omega),h.offset]
      obtain ⟨k,tail,eq,data⟩ := h.data
      rw [← eq]
      exact MemberWalk.publish exit all p.constants ptr offset (by omega) p.bound
        (data.keep p.args (d.widen (fun _ q => .inl q))) safe wv
    next failed =>
      rw [ite_eq_right failed] at result
      exact result

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.MemberWalk

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked

theorem highMember (exit : HighEpilogue) (call : HighQuoteCall)
    (invokeCmp : HighStrcmpInvoke) (cmp : Transport.HighStrcmp) : HighMember := by
  intro σ _ _ _ _ _ _ _ _ s t n i j parent xs names p safe walk
  have result := MemberWalk.run exit call invokeCmp cmp p safe walk
  cases eq : Doc.Member.parse n names xs with
  | none => rw [eq] at result; exact result
  | some pair =>
    obtain ⟨key,tail⟩ := pair
    rw [eq] at result
    exact result

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
