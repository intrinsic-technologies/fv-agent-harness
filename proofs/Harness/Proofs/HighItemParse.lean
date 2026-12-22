import Harness.Proofs.HighItemFrame
import Harness.Proofs.HighItemOps
import Harness.Proofs.HighStrcmpInvoke
import Harness.Proofs.ProcessService.HighRememberInvoke
import Harness.Proofs.ProcessService.HighUnpackInvoke

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.ProjectItem
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u : X86.State σ} {m : σ} {i j k pc : Nat} {x : Word}
  {bs xs ys : Bytes}

variable {seen : List Bytes}

variable {items : List Item}

open Transport (SafeReturn CertWalk CertCursor CertStep HighStrcmp)

variable {tab : Table} {f : Fields.Index}

variable [Separate σ] [StackModel σ]

theorem unpackItem (exit : HighEpilogue) (unpack : HighUnpack)
    (p : At s t 0x39b3 tab seen items)
    (idx : field32 t.external (frameAt s 48) i) (pos : 0 < i) (lt : i < tab.limit) :
    match tab.fields i with
    | none => Reject s
    | some f => if f.bits ≠ 0 then
        ∃ u, Parsed s u t.external 0x39cd tab seen items f ∧ dword u 13 = f.bits
      else Reject s := by
  have := p.args.depth
  have := p.args.room.2
  have := p.args.localNat 224 (by decide)
  have := p.table.bound
  obtain ⟨b,hb,gb⟩ := step39b3 (CertCursor.start (p.site itemFound)) (p.read 48 4 (by decide) (by decide))
  have index : memLoad t.external (gpr t 5 + (-48#64)) 32 = BitVec.ofNat 32 i := by
    rw [p.bp]; exact idx
  rw [index] at gb
  obtain ⟨c,hc,gc⟩ := step39b6 hb
  have pc := p.later hc (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl)
  have := pc.spNat
  obtain ⟨d,w,callStep⟩ := step39bd (pc.site itemFound) pc.pushRoom
  have inv := pc.invoke p.ro w (Nat.lt_of_lt_of_le (by decide) p.wide)
  obtain ⟨e,r,de,grid,walk⟩ := inv.certUnpack unpack callStep pc.table pos lt (by rw [dword,gc,gb]; exact low32 _)
    (x := frameAt s 224) (by rw [gc,gb]; change gpr t 5 + (-224#64) = _; rw [p.bp]; rfl) (by omega) (by omega)
  have qe : InReply s e 0x39c2 0 :=
    ⟨pc.after r de (by unfold ReplyLocal Spills SpanAt; intros; omega),pc.safe,pc.cert.join walk⟩
  have pe : At s e 0x39c2 tab seen items :=
    ⟨qe,(r.saved 12 (by decide)).trans pc.rows,by rw [dword,r.saved 15 (by decide)]; exact pc.zero,
      pc.table.move de (by unfold TableAway Spills SpanAt; intros; omega),
      pc.names.transport de (by unfold Spills SpanAt; intros; omega),
      pc.batch.move p.args de (by unfold TableAway Spills SpanAt; intros; omega)
        (by unfold BatchArea Spills SpanAt; intros; omega),p.ro⟩
  have ch : Changed t.external e.external (Projection.Writes s) := by
    rw [← hc.mem]; exact de.widen (by unfold Projection.Writes Spills SpanAt; intros; omega)
  obtain ⟨y,hy,gy,fy⟩ := step39c2 (CertCursor.start (pe.site itemFound))
  obtain ⟨z,hz,gz⟩ := step39c4 hy
  rw [fy,dword,r.result,low32] at hz
  have pz := pe.later hz (by rw [gz,gy]) (by rw [gz,gy]) (by rw [gz,gy]) (by rw [gz,gy]) (by rw [gz,gy])
  cases eq : tab.fields i with
  | none =>
    rw [eq,presence,beq_self_eq_true] at pz
    exact rejectProjection exit pz.toChecked pz.zero
  | some f =>
    rw [eq,presence] at pz
    by_cases good : f.bits ≠ 0
    · rw [beq_eq_false_iff_ne.mpr good] at pz
      have h : At s z 0x39ca tab seen items := pz
      obtain ⟨u,hu,gu⟩ := step39ca (CertCursor.start (h.site itemFound))
      have bits : dword z 0 = f.bits := by rw [dword,gz,gy,r.result,low32,eq]; rfl
      rw [bits] at gu
      dsimp only
      rw [ite_eq_left good]
      exact ⟨u,⟨h.later hu (by rw [gu]; rfl) (by rw [gu]; rfl) (by rw [gu]; rfl) (by rw [gu]; rfl) (by rw [gu]; rfl),by rw [hu.mem,hz.mem]; exact ch,
        by rw [hu.mem,hz.mem]; exact grid f eq,p.table.below pos lt eq⟩,by rw [dword,gu]; exact low32 _⟩
    · have zero := Decidable.not_not.mp good
      rw [zero,beq_self_eq_true] at pz
      dsimp only
      rw [ite_eq_right good]
      exact rejectProjection exit pz.toChecked pz.zero

theorem readStatus (exit : HighEpilogue) (cmp : HighStrcmp)
    (p : Parsed s t m 0x39d8 tab seen items f) (arg : gpr t 0 = BitVec.ofNat 64 (f.get 0)) :
    match (tab.row (f.get 0)).string with
    | none => Reject s
    | some bs => ∃ u, Parsed s u m 0x3a02 tab seen items f ∧
        (dword u 0 = 0 ↔ bs = literal "completed") ∧ gpr u 13 = gpr t 13 ∧ gpr u 14 = gpr t 14 := by
  have small := p.small 0
  obtain ⟨b,hb,gb⟩ := step39d8 (CertCursor.start (p.site itemFound))
  rw [arg,show (0 : Word) = 0#64 from rfl,rowAddress] at gb
  have pb := p.later hb (by rw [gb]; rfl) (by rw [gb]; rfl) (by rw [gb]; rfl) (by rw [gb]; rfl) (by rw [gb]; rfl)
  have loc : gpr b 12 + (gpr b 0 <<< (2 : Nat)) + 0 = cell (f.get 0) 0 := by
    rw [pb.rows,gb]; rfl
  obtain ⟨c,hc,gc,fc⟩ := step39dc (CertCursor.start (pb.site itemFound)) (by
    rw [loc]; exact pb.loaded.read (cell_area small (by decide)))
  obtain ⟨d,hd,gd⟩ := step39e1 hc
  rw [fc,loc] at hd
  have pd := pb.later hd (by rw [gd,gc]) (by rw [gd,gc]) (by rw [gd,gc]) (by rw [gd,gc]) (by rw [gd,gc])
  have str := pb.table.string _ (p.below 0)
  generalize (tab.row (f.get 0)).string = val at str ⊢
  cases str with
  | other ne =>
    rw [beq_eq_false_iff_ne.mpr ne] at pd
    exact rejectProjection exit pd.toChecked pd.zero
  | string kind data =>
    rw [show memLoad _ _ 32 = _ from kind,show BitVec.ofNat 32 3 = (3 : BitVec 32) from rfl,
      beq_self_eq_true] at pd
    have ok : Parsed s d m 0x39e7 tab seen items f := pd
    have q := ok
    have off : gpr d 12 + (gpr d 0 <<< (2 : Nat)) + 12 = cell (f.get 0) 12 := by
      rw [q.rows,gd,gc,gb]; rfl
    obtain ⟨l,hl,field,src⟩ := data.source
    obtain ⟨e,he,ge⟩ := step39e7 (CertCursor.start (q.site itemFound)) (by
      rw [off]; exact q.loaded.read (cell_area small (by decide)))
    rw [off,hd.mem,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at ge
    obtain ⟨r,hr,gr⟩ := step39ec he
    obtain ⟨g,hg,gg⟩ := step39f3 hr
    have ptr : gpr r 7 + gpr r 0 = bump decoded l := by rw [BitVec.add_comm,gr,ge]; rfl
    rw [ptr] at gg
    obtain ⟨h,hh,gh⟩ := step39f6 hg
    have ph := q.later hh (by rw [gh,gg,gr,ge]; rfl) (by rw [gh,gg,gr,ge]; rfl) (by rw [gh,gg,gr,ge]; rfl) (by rw [gh,gg,gr,ge]; rfl) (by rw [gh,gg,gr,ge]; rfl)
    obtain ⟨w,hw,callStep⟩ := step39fd (ph.site itemFound) ph.pushRoom
    have inv := ph.invoke p.ro hw (Nat.lt_of_lt_of_le (by decide) p.wide)
    obtain ⟨u,x,back,ch,eq,walk⟩ := inv.certStrcmp cmp callStep (by rw [hh.mem,hd.mem,gh,gg]; exact src)
      Projection.readStatusName (by rw [gh]; rfl)
    exact ⟨u,ph.spills back ch (by decide) walk,eq,
      by rw [back.saved 13 (by decide),gh,gg,gr,ge,gd,gc,gb]; rfl,
      by rw [back.saved 14 (by decide),gh,gg,gr,ge,gd,gc,gb]; rfl⟩

theorem checkStatus (exit : HighEpilogue) (cmp : HighStrcmp)
    (p : Parsed s t m 0x39cd tab seen items f) (bits : dword t 13 = f.bits) :
    if f.get 0 = 0 ∨ (tab.row (f.get 0)).string = some (literal "completed") then
      ∃ u, Parsed s u m 0x3a0a tab seen items f ∧ dword u 13 = f.bits
    else Reject s := by
  obtain ⟨b,hb,gb⟩ := step39cd (CertCursor.start (p.site itemFound)) (p.read 224 4 (by decide) (by decide))
  rw [p.wideField 0 224 (by decide) (by decide)] at gb
  obtain ⟨c,hc,gc,fc⟩ := step39d3 hb
  obtain ⟨d,hd,gd⟩ := step39d6 hc
  have x : gpr b 0 = BitVec.ofNat 64 (f.get 0) := by rw [gb]; rfl
  rw [fc,x] at hd
  have pd := p.later hd (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl)
  have reg : dword d 13 = f.bits := by rw [dword,gd,gc,gb]; exact bits
  by_cases none : f.get 0 = 0
  · rw [ite_eq_left (.inl none)]
    rw [none,show BitVec.ofNat 64 0 = (0 : Word) from rfl,beq_self_eq_true] at pd
    exact ⟨d,pd,reg⟩
  have ne : BitVec.ofNat 64 (f.get 0) ≠ 0 := by
    have := p.small 0
    rw [Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat]; change _ ≠ 0; omega
  rw [beq_eq_false_iff_ne.mpr ne] at pd
  have q : Parsed s d m 0x39d8 tab seen items f := pd
  have run := readStatus exit cmp q (by rw [gd,gc]; exact x)
  cases e : (tab.row (f.get 0)).string with
  | none =>
    rw [e] at run
    simpa only [none,false_or,reduceCtorEq,ite_false] using run
  | some bs =>
    rw [e] at run
    obtain ⟨r,pr,same,save,_⟩ := run
    obtain ⟨y,hy,gy,fy⟩ := step3a02 (CertCursor.start (pr.site itemFound))
    obtain ⟨u,hu,gu⟩ := step3a04 hy
    rw [fy] at hu
    have pu := pr.later hu (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy])
    simp only [none,false_or,Option.some.injEq]
    split
    · next eq =>
      rw [same.mpr eq,beq_self_eq_true] at pu
      exact ⟨u,pu,by rw [dword,gu,gy,save]; exact reg⟩
    · next ne =>
      rw [beq_eq_false_iff_ne.mpr (fun e => ne (same.mp e))] at pu
      exact rejectProjection exit pu.toChecked pu.zero

theorem rememberItem (exit : HighEpilogue) (memorise : HighRemember)
    (p : Parsed s t m 0x3a0a tab seen items f) (bits : dword t 13 = f.bits) :
    match Projection.remember tab (f.get 5) seen with
    | none => Reject s
    | some next => ∃ u, Parsed s u m 0x3a1d tab next items f ∧ dword u 13 = f.bits := by
  obtain ⟨b,hb,gb⟩ := step3a0a (CertCursor.start (p.site itemFound)) (p.read 204 4 (by decide) (by decide))
  rw [p.field 5 204 (by decide) (by decide)] at gb
  have pb := p.later hb (by rw [gb]; rfl) (by rw [gb]; rfl) (by rw [gb]; rfl) (by rw [gb]; rfl) (by rw [gb]; rfl)
  obtain ⟨c,w,callStep⟩ := step3a10 (pb.site itemFound) pb.pushRoom
  have inv := pb.invoke p.ro w (Nat.lt_of_lt_of_le (by decide) p.wide)
  have res := inv.certRemember memorise callStep pb.table pb.names (by rw [dword,gb]; exact low32 _) (p.below 5)
  cases e : Projection.remember tab (f.get 5) seen with
  | none =>
    rw [e] at res
    obtain ⟨d,r,ch,walk⟩ := res
    have pd : InReply s d 0x3a15 0 := ⟨pb.afterRemember r ch,pb.safe,pb.cert.join walk⟩
    obtain ⟨y,hy,gy,fy⟩ := step3a15 (CertCursor.start (pd.site itemFound))
    obtain ⟨u,hu,gu⟩ := step3a17 hy
    rw [fy,dword,r.result] at hu
    exact rejectProjection exit (pd.later hu (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy]))
      (by rw [dword,gu,gy,r.saved 15 (by decide)]; exact pb.zero)
  | some next =>
    rw [e] at res
    obtain ⟨d,r,ch,ids,walk⟩ := res
    have pd := pb.remembered r ch ids walk
    obtain ⟨y,hy,gy,fy⟩ := step3a15 (CertCursor.start (pd.site itemFound))
    obtain ⟨u,hu,gu⟩ := step3a17 hy
    rw [fy,dword,r.result] at hu
    exact ⟨u,pd.later hu (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy]),
      by rw [dword,gu,gy,r.saved 13 (by decide),gb]; exact bits⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.ProjectItem
