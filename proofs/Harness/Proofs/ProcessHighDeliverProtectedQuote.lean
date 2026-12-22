import Harness.Proofs.ProcessHighDeliverProtectedQuoteBytes

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Quote.Protected
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)
open ServiceElf.Transport (SafeReturn)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {stop pc : Nat} {p : Word} {pat raw : Bytes} {r : Option Bytes} {ch : UInt8}

open _root_.JobChannel.Harness

variable [StackModel σ] [Separate σ]

theorem certIteration (test : ProtectedEatContract σ) (h : ProtectedRun s t 0x2fa0 stop i (ch :: raw) xs) :
    ProtectedOutcome s stop i (ch :: raw) (eat xs (escapeByte ch)) := by
  have addr : gpr t 14 + (gpr t 15 <<< (0 : Nat)) + 0 = bump (gpr s 6) i := by
    rw [h.regs.base,h.regs.index,BitVec.shiftLeft_zero,wordZero]; rfl
  have src := h.saved.live.source h.source.data h.source.range
  obtain ⟨a,pa,ga⟩ := step2fa0 (PrivateCursor.start h.toSite)
    (by rw [addr,← bump_zero (bump (gpr s 6) i)]; exact src.read 0 (by simp))
  rw [addr,← bump_zero (bump (gpr s 6) i),resident8 src.data 0 (by simp)] at ga
  have val : gpr a 0 = ch.toBitVec.setWidth 64 := by rw [ga]; rfl
  have ha := h.write pa ga
  have ptr : gpr a 5 + 0xffffffffffffffd7 = slot s 7 := frameOffset ha.regs 7
  obtain ⟨b,w⟩ := step2fa5 ha.toSite
    (by rw [ptr]; exact ha.saved.live.write (ha.writable 7 1 (by decide)))
  obtain ⟨hb,_⟩ := ha.put w ptr (by decide)
  have localByte : Resident b.external (slot s 7) [ch] := by
    rw [← ptr]; apply oneByte w.toPutBlock
    rw [octet,val,Controller.octet_wide]
  obtain ⟨c,pc,gc,fc⟩ := step2fa8 (PrivateCursor.start hb.toSite)
  obtain ⟨u,pu,gu⟩ := step2fac pc
  have nat : (gpr b 0).toNat = ch.toNat := by
    rw [w.regs,val,Controller.UTF8.byteWord,Controller.natWord (by have := ch.toNat_lt; omega)]
  rw [fc,nat] at pu
  have next := hb.same pu (gu.trans gc)
  have value : gpr u 0 = ch.toBitVec.setWidth 64 := by rw [gu,gc,w.regs,val]
  by_cases small : ch.toNat < 32
  · rw [decide_eq_true (by omega)] at next
    exact certControlByte test next ch value small
  · rw [decide_eq_false (by omega)] at next
    exact certPrintable test next ch value small (pu.mem.symm ▸ localByte)

omit [Separate σ] [StackModel σ] in
theorem certIncrement (h : ProtectedRun s t 0x3011 stop i (ch :: raw) xs) :
    ∃ u, ProtectedRun s u (if raw = [] then 0x3019 else 0x2fa0) stop (i+1) raw xs := by
  obtain ⟨a,pa,ga⟩ := step3011 (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb,fb⟩ := step3014 pa
  obtain ⟨u,pu,gu⟩ := step3017 pb
  have count : gpr a 12 = word (i+1+raw.length) := by
    rw [show i+1+raw.length = i + (ch::raw).length by simp only [List.length_cons]; omega,ga]
    exact h.regs.total
  have idx : gpr a 15 = word (i+1) := by
    rw [ga,h.regs.index]
    change word i + 1 = word (i+1)
    unfold Controller.word; rw [BitVec.ofNat_add]; rfl
  rw [fb,count,idx] at pu
  have ok : ProtectedActive code s u (if raw = [] then 0x3019 else 0x2fa0) := by
    have hc := h.toProtectedActive.move pu (by rw [gu,gb,ga]; rfl)
    by_cases empty : raw = []
    · subst raw; rw [List.length_nil,Nat.add_zero,beq_self_eq_true] at hc; exact hc
    have small := h.src.next.small
    have ne : word (i+1+raw.length) ≠ word (i+1) := by
      rw [Ne,← BitVec.toNat_inj,Controller.natWord (by omega),Controller.natWord (by omega)]
      have := List.length_pos_iff.mpr empty
      omega
    rw [beq_eq_false_iff_ne.mpr ne] at hc
    rw [ite_eq_right empty]; exact hc
  refine ⟨u,ok,⟨?_,?_,?_,?_,?_,?_⟩,h.src.next,pu.mem.symm ▸ h.rem⟩
  · rw [gu,gb,ga]; exact h.regs.cur
  · rw [gu,gb,ga]; exact h.regs.frame
  · rw [gu,gb,count]
  · rw [gu,gb,ga]; exact h.regs.table
  · rw [gu,gb,ga]; exact h.regs.base
  · rw [gu,gb,idx]

theorem certLoop (test : ProtectedEatContract σ) (h : ProtectedRun s t (if raw = [] then 0x3019 else 0x2fa0) stop i raw xs) :
    BothResult s stop (eat xs (escape raw ++ [34])) := by
  induction raw generalizing t i xs with
  | nil => exact certClose test h.toProtectedActive h.regs.cur h.rem
  | cons ch raw ih =>
    rw [ite_eq_right (by simp)] at h
    obtain step := certIteration test h
    have e : escape (ch :: raw) = escapeByte ch ++ escape raw := rfl
    rw [e,List.append_assoc,eatAppend]
    cases eq : eat xs (escapeByte ch) <;> rw [eq] at step
    · exact step
    · obtain ⟨u,hu⟩ := step
      obtain ⟨v,hv⟩ := certIncrement hu
      exact ih hv

theorem certEntered (test : ProtectedEatContract σ) (h : ProtectedActive code s t 0x2f8a) (src : Source s 0 raw)
    (loc : gpr t 3 = gpr s 7) (bp : gpr t 5 = slotSP s 1)
    (base : gpr t 14 = gpr s 6) (size : dword t 15 = word32 raw.length)
    (rem : Remaining t.external (gpr s 7) stop xs) :
    BothResult s stop (eat xs (escape raw ++ [34])) := by
  obtain ⟨a,pa,ga,fa⟩ := step2f8a (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := step2f8d pa
  rw [fa,size] at pb
  by_cases empty : raw = []
  · subst raw
    exact certClose test (h.move pb (by rw [gb,ga])) (by rw [gb,ga,loc]) (pb.mem.symm ▸ rem)
  have small := src.small
  rw [Nat.zero_add] at small
  rw [Controller.UTF8.nonzero (List.length_pos_iff.mpr empty) small] at pb
  obtain ⟨c,pc,gc⟩ := step2f93 pb
  obtain ⟨d,pd,gd⟩ := step2f96 pc
  obtain ⟨u,pu,gu⟩ := step2f99 pd
  apply certLoop test (t := u) (i := 0)
  rw [ite_eq_right empty]
  refine ⟨h.move pu (by rw [gu,gd,gc,gb,ga]; rfl),⟨?_,?_,?_,?_,?_,?_⟩,
    src,pu.mem.symm ▸ rem⟩
  · rw [gu,gd,gc,gb,ga]; exact loc
  · rw [gu,gd,gc,gb,ga]; exact bp
  · rw [gu,gd,gc,Nat.zero_add]
    change (dword b 15).setWidth 64 = _
    have len : dword b 15 = word32 raw.length := by rw [dword,gb,ga]; exact size
    rw [len,widen32 small]
  · rw [gu]; rfl
  · rw [gu,gd,gc,gb,ga]; exact base
  · rw [gu,gd,BitVec.xor_self]; rfl

theorem quotedRet (test : ProtectedEatContract σ) (site : Binary.Site code s 0x2f5a) (args : ParserArgs s p xs)
    (fromHistory : (gpr s 6).toNat + raw.length ≤ 0x1008a7744)
    (source : Buffer s.external (gpr s 6) raw) (len : dword s 2 = word32 raw.length)
    (safe : SafeReturn (stackTop s)) :
    BothResult s (p.toNat + xs.length) (eat xs (quoted raw)) := by
  have small : raw.length < 2^32 := by
    have read := source.range
    unfold Readable Writable at read
    omega
  have src : Source s 0 raw :=
    ⟨by omega,by omega,by rw [bump_zero]; exact source⟩
  obtain ⟨a,ha,bp⟩ := saveFrame site args.start
  obtain ⟨b,hb,v,kb⟩ := protectedActiveStart ha args found (step2f67 ha.toSite) safe
  have keep : ∀ r, r ≠ 4 → r ≠ 5 → gpr b r = gpr s r :=
    fun r n m => (kb r (by simpa using n)).trans (ha.keep r n m)
  obtain ⟨c,pc,gc⟩ := step2f68 (PrivateCursor.start hb.toSite)
  obtain ⟨d,pd,gd⟩ := step2f6b pc
  obtain ⟨e,pe,ge⟩ := step2f6e pd
  obtain ⟨f,pf,gf⟩ := step2f71 pe
  obtain ⟨g,pg,gg⟩ := step2f78 pf
  have hg := hb.move pg (by rw [gg,gf,ge,gd,gc]; rfl)
  obtain ⟨u,hu⟩ := hg.literal test found (Nat.lt_of_lt_of_le (by decide) site.wide)
    (step2f7d pg.toSite) (pg.mem.symm ▸ v)
    (by rw [gg,gf,ge,gd,gc]; exact keep _ (by decide) (by decide)) stringImage.1
    (by rw [gg,gf]; rfl) (by rw [dword,gg]; rfl)
  obtain ⟨j,pj,gj,fj⟩ := step2f82 (PrivateCursor.start hu.point.toSite)
  obtain ⟨k,pk,gk⟩ := step2f84 pj
  rw [fj,dword,hu.value] at pk
  have point := hu.point.move pk (by rw [gk,gj])
  rw [quoted,List.append_assoc,eatAppend]
  cases eq : eat xs [34] with
  | none =>
    rw [eq] at point
    exact certFail point
  | some ys =>
    rw [eq] at point
    have input := hu.remaining (stop := p.toNat + xs.length) rfl (pg.mem.symm ▸ v)
    rw [eq] at input
    refine certEntered test (xs := ys) point src ?_ ?_ ?_ ?_ (pk.mem.symm ▸ input)
    · rw [gk,gj,hu.kept 3 (by decide),gg,gf,ge,gd,gc]
      exact keep 7 (by decide) (by decide)
    · rw [gk,gj,hu.kept 5 (by decide),gg,gf,ge,gd,gc]
      exact (kb 5 (by decide)).trans bp
    · rw [gk,gj,hu.kept 14 (by decide),gg,gf,ge,gd,gc]
      exact keep 6 (by decide) (by decide)
    · rw [dword,gk,gj,hu.kept 15 (by decide),gg,gf,ge,gd,gc]
      change ((dword b 2).setWidth 64).setWidth 32 = _
      rw [low32,dword,keep 2 (by decide) (by decide)]; exact len

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Quote.Protected

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine

theorem protectedQuoted (text : ProtectedText) : ProtectedQuoted := by
  intro σ mem bind translate events model data stack separate s p xs raw site args bound source len safe away
  obtain ⟨u,parsed,_,held⟩ := Quote.Protected.quotedRet
    (fun atEntry input good dest => text.eat atEntry input good dest) site args bound source len safe
  exact ⟨u,parsed,held away⟩

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
