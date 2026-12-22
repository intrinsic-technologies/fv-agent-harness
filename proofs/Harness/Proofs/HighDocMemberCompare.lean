import Harness.Proofs.HighDocMemberReadOps
import Harness.Proofs.HighDocReject
import Harness.Proofs.HighStrcmpInvokeSpec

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

variable [Separate σ] [StackModel σ]

theorem compareKey (invokeCmp : HighStrcmpInvoke) (cmp : Transport.HighStrcmp)
    (p : Doc.Member.Probe s t 0x324e i idx fuel key)
    (nm : Doc.Name t.external j idx name) (limit : j ≤ 4194304) (walk : CertWalk s t) :
    ∃ v, Decode.InReply s v 0x326c 0 ∧ Changed t.external v.external (Doc.Member.Spill s) ∧
      (dword v 0 = 0 ↔ key = name) ∧ gpr v 12 = rowIndex idx ∧
      gpr v 13 = values ∧ dword v 14 = BitVec.ofNat 32 fuel ∧ gpr v 15 = gpr t 15 ∧ CertWalk s v := by
  obtain ⟨k,hk,hf,str⟩ := nm.row
  have small := Nat.le_trans (Nat.le_of_lt p.small) p.bound
  obtain ⟨a,ha,ga⟩ := x324e (CertCursor.start (p.site memberFound))
  obtain ⟨c,hc,gc⟩ := x3251 ha
  have pos : gpr c 12 = rowIndex idx := by
    have eq : gpr a 0 = BitVec.ofNat 64 idx := by
      rw [ga]; change (dword t 12).setWidth 64 = _
      rw [dword,p.pos,u32_narrow,u32_widen (by omega)]
    rw [gc,eq]; exact rowAddress idx
  have addr : gpr c 10 + (gpr c 12 <<< (2 : Nat)) + 8 = cell idx 8 := by
    rw [pos,show gpr c 10 = values by rw [gc,ga]; exact p.ptr]; rfl
  have live : Loaded c.external := hc.mem.symm ▸ p.loaded
  obtain ⟨d,hd,gd⟩ := x3255 hc (by rw [addr]; exact live.read (cell_area small (by decide)))
  unfold field32 at hf
  rw [addr,hc.mem,hf,u32_widen (by omega)] at gd
  obtain ⟨e,he,ge⟩ := x325a hd
  obtain ⟨f,hf,gf⟩ := x3261 he
  obtain ⟨g,hg,gg⟩ := x3264 hf
  have right : gpr g 6 = bump decoded k := by
    rw [gg,gf,ge,gd]
    change BitVec.ofNat 64 k + decoded = _
    rw [BitVec.add_comm]; rfl
  have pg := p.later hg.toCursor (by rw [gg,gf,ge,gd,gc,ga]; rfl)
    (by rw [gg,gf,ge,gd,gc,ga]; rfl) (by rw [gg,gf,ge,gd,gc,ga]; rfl)
  obtain ⟨h,w,edge⟩ := x3267 (pg.site memberFound) pg.pushRoom
  have call := pg.invoke p.ro w (by have := p.wide; change 0x10000326c < _; omega)
  obtain ⟨v,r,ret,ch,answer,wv⟩ := invokeCmp.compareStrings (xs := key) (ys := name) call cmp edge
    (by rw [hg.mem,gg,gf,ge,gd,gc,ga]; exact p.word) (by rw [hg.mem,right]; exact str) (by decide)
  refine ⟨v,pg.afterSpills ret ch (by decide),?_,answer,?_,?_,?_,?_,
    (walk.join hg.cert).join wv⟩
  · have := pg.spNat
    have := pg.args.depth
    rw [hg.mem] at ch
    exact ch.widen (by unfold Spills Doc.Member.Spill; intros; omega)
  · rw [ret.saved 12 (by decide),gg,gf,ge,gd]; exact pos
  · rw [ret.saved 13 (by decide),gg,gf,ge,gd,gc,ga]; exact p.table
  · rw [dword,ret.saved 14 (by decide),gg,gf,ge,gd,gc,ga]; exact p.counter
  · rw [ret.saved 15 (by decide),gg,gf,ge,gd,gc,ga]; rfl

theorem decrement (exit : HighEpilogue) (p : Doc.Member.Probe s t 0x3245 i idx (fuel+1) key) (limit : fuel < 128)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    if fuel = 0 then ∃ u, ReplyDone s u [] ∧ CertWalk s u else
    ∃ u, Doc.Member.Probe s u 0x324e i idx fuel key ∧ u.external = t.external ∧ CertWalk s u := by
  obtain ⟨a,ha,ga,fa⟩ := x3245 (CertCursor.start (p.site memberFound))
  obtain ⟨u,hu,gu⟩ := x3248 ha
  have eq : dword t 14 - 1 = BitVec.ofNat 32 fuel := by
    rw [p.counter,BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  have cmp : (BitVec.ofNat 32 fuel == 0) = decide (fuel = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,u32_nat (by omega)]; rfl
  rw [fa,eq,cmp] at hu
  have pu := p.later hu.toCursor (by rw [gu,ga]; rfl) (by rw [gu,ga]; rfl) (by rw [gu,ga]; rfl)
  split
  next h => rw [decide_eq_true h] at pu; exact Checked.reject pu exit safe (walk.join hu.cert)
  next h =>
    rw [decide_eq_false h] at pu
    refine ⟨u,⟨pu,p.ro,by rw [gu,ga]; exact p.ptr,by rw [gu,ga]; exact p.table,
      by rw [gu,ga]; exact p.pos,?_,by rw [hu.mem,gu,ga]; exact p.word,
      by rw [hu.mem]; exact p.row,p.bound,p.small⟩,hu.mem,walk.join hu.cert⟩
    rw [dword,gu,ga,eq]; exact low32 _

theorem compareNext (exit : HighEpilogue) (invokeCmp : HighStrcmpInvoke) (cmp : Transport.HighStrcmp)
    (p : Doc.Member.Probe s t 0x324e i idx fuel key)
    (nm : Doc.Name t.external j idx name) (limit : j ≤ 4194304)
    (link : field32 t.external (cell idx 4) k) (endAt : k ≤ i)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    if key = name then ∃ u, ReplyDone s u [] ∧ CertWalk s u else
      ∃ u, Changed t.external u.external (Doc.Member.Spill s) ∧
        (if k < i then Doc.Member.Probe s u 0x3245 i k fuel key
         else Decode.InReply s u 0x3282 0 ∧ gpr u 10 = values) ∧ CertWalk s u := by
  obtain ⟨v,pv,ch,ans,pos,table,count,word,wv⟩ := compareKey invokeCmp cmp p nm limit walk
  obtain ⟨a,ha,ga,fa⟩ := x326c (CertCursor.start (pv.site memberFound))
  obtain ⟨b,hb,gb⟩ := x326e ha
  rw [fa] at hb
  split
  next eq =>
    rw [ans.mpr eq,beq_self_eq_true] at hb
    exact Checked.reject (pv.later hb.toCursor (by rw [gb,ga]) (by rw [gb,ga]) (by rw [gb,ga]))
      exit safe (wv.join hb.cert)
  next ne =>
    rw [beq_eq_false_iff_ne.mpr (mt ans.mp ne)] at hb
    have small := p.bound
    have := p.args.depth
    have bound := p.small
    obtain ⟨c,hc,gc⟩ := x3274 hb
    have addr : gpr c 13 + (gpr c 12 <<< (2 : Nat)) + 4 = cell idx 4 := by
      rw [gc,gb,ga]; change gpr v 13 + (gpr v 12 <<< (2 : Nat)) + 4 = _
      rw [table,pos]; rfl
    have live : Loaded c.external := hc.mem.symm ▸ pv.loaded
    obtain ⟨d,hd,gd⟩ := x3277 hc (by rw [addr]; exact live.read (cell_area (by omega) (by decide)))
    have cl := cell_nat (i := idx) (k := 4) (by omega) (by decide)
    have val : gpr d 12 = BitVec.ofNat 64 k := by
      unfold field32 at link
      rw [gd,addr,hc.mem,ch.load _ _ (by omega) (by unfold Doc.Member.Spill; intros; omega),link,
        u32_widen (by omega)]
      rfl
    have pd := pv.later hd.toCursor (by rw [gd,gc,gb,ga]; rfl)
      (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
    obtain ⟨e,he,ge,fe⟩ := x327c hd (pd.read 48 4 (by decide) (by decide))
    obtain ⟨u,hu,gu⟩ := x3280 he
    have row : memLoad v.external (frameAt s 48) 64 = BitVec.ofNat 64 i := by
      have := p.args.room.2
      have := p.args.localNat 48 (by decide)
      rw [ch.load _ _ (by omega) (by unfold Doc.Member.Spill; intros; omega),p.row]
    have frame : gpr d 5 + (-48#64) = frameAt s 48 := by rw [pd.bp]; rfl
    rw [fe,frame,hd.mem,Fields.truncLoad,row,u32_narrow,u32_nat (by omega),
      dword,val,u32_narrow,u32_nat (by omega)] at hu
    have pu := pv.later hu.toCursor (by rw [gu,ge,gd,gc,gb,ga]; rfl)
      (by rw [gu,ge,gd,gc,gb,ga]; rfl) (by rw [gu,ge,gd,gc,gb,ga]; rfl)
    have ptr : gpr u 10 = values := by rw [gu,ge,gd,gc,gb,ga]; exact table
    refine ⟨u,by rw [hu.mem]; exact ch,?_,wv.join hu.cert⟩
    split
    next hk =>
      rw [decide_eq_true hk] at pu
      refine ⟨pu,p.ro,ptr,by rw [gu,ge,gd,gc,gb,ga]; exact table,
        by rw [gu,ge]; exact val,by rw [dword,gu,ge,gd,gc,gb,ga]; exact count,
        ?_,by rw [hu.mem]; exact row,p.bound,hk⟩
      have eq : gpr u 15 = gpr t 15 := by rw [gu,ge,gd,gc,gb,ga]; exact word
      rw [hu.mem,eq]
      have := p.word.hi
      refine ⟨p.word.lo,p.word.hi,p.word.clean,ch.bytes p.word.bytes ?_ ?_⟩
      · simp only [List.length_append,List.length_cons,List.length_nil]; omega
      · unfold Doc.Member.Spill; simp only [List.length_append,List.length_cons,List.length_nil]; intros; omega
    next hk => rw [decide_eq_false hk] at pu; exact ⟨pu,ptr⟩

theorem compareLoop (exit : HighEpilogue) (invokeCmp : HighStrcmpInvoke) (cmp : Transport.HighStrcmp)
    (p : Doc.Member.Probe s t 0x3245 i idx fuel key)
    (prior : Previous t.external j i idx names) (limit : j ≤ 4194304)
    (le : fuel ≤ 128) (pos : 0 < fuel) (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    if names.length < fuel ∧ key ∉ names then
      ∃ u, Decode.InReply s u 0x3282 0 ∧ gpr u 10 = values ∧ Changed t.external u.external (Doc.Member.Spill s) ∧
        CertWalk s u
    else ∃ u, ReplyDone s u [] ∧ CertWalk s u := by
  induction names generalizing fuel t idx with
  | nil =>
    cases prior
    exact (Nat.lt_irrefl _ p.small).elim
  | cons name names ih =>
    cases prior with
    | @cons idx k _ _ adv nm link tail =>
      cases fuel with
      | zero => omega
      | succ f =>
        have step := decrement exit p (by omega) safe walk
        by_cases empty : f = 0
        · rw [ite_eq_left empty] at step
          rw [ite_eq_right (by simp [empty])]
          exact step
        rw [ite_eq_right empty] at step
        obtain ⟨a,pa,mem,wa⟩ := step
        have bound := (priorKeep tail p.args Changed.refl p.bound limit).2
        have next := compareNext exit invokeCmp cmp pa (mem.symm ▸ nm) limit (mem.symm ▸ link)
          bound safe wa
        by_cases eq : key = name
        · rw [ite_eq_left eq] at next
          rw [ite_eq_right (by simp [eq])]
          exact next
        rw [ite_eq_right eq] at next
        obtain ⟨u,ch,res,wu⟩ := next
        rw [mem] at ch
        simp only [List.length_cons,Nat.succ_lt_succ_iff,List.mem_cons,eq,false_or]
        by_cases small : k < i
        · rw [ite_eq_left small] at res
          have rest := (priorKeep tail p.args (ch.widen fun _ h => .inl h) p.bound limit).1
          have final := ih res rest (by omega) (by omega) wu
          split
          next ok =>
            rw [ite_eq_left ok] at final
            obtain ⟨v,pv,ptr,h,wv⟩ := final
            exact ⟨v,pv,ptr,ch.trans h,wv⟩
          next bad => rw [ite_eq_right bad] at final; exact final
        rw [ite_eq_right small] at res
        cases tail with
        | nil =>
          rw [ite_eq_left (by simp [Nat.pos_of_ne_zero empty])]
          exact ⟨u,res.1,res.2,ch,wu⟩
        | cons adv' _ _ rest =>
          have := (priorKeep rest p.args Changed.refl p.bound limit).2
          omega

theorem scanKeys (exit : HighEpilogue) (invokeCmp : HighStrcmpInvoke) (cmp : Transport.HighStrcmp)
    (p : Doc.Member.Index s t u n i j idx key rest)
    (ro : Constants s.external) (hi : i ≤ 65536)
    (prior : Previous u.external j i idx names)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s u) :
    if names.length < 128 ∧ key ∉ names then
      ∃ v, Decode.InReply s v 0x3282 0 ∧ gpr v 10 = values ∧ Changed u.external v.external (Doc.Member.Spill s) ∧
        CertWalk s v
    else ∃ v, ReplyDone s v [] ∧ CertWalk s v := by
  obtain ⟨k,tail,_,data⟩ := p.data
  have := data.low
  have := data.len
  have := data.bound
  have fit : j ≤ 4194304 := by omega
  have lim := (priorKeep prior p.args Changed.refl hi fit).2
  obtain ⟨a,ha,ga,fa⟩ := x322a (CertCursor.start (p.site memberFound)) (p.read 48 8 (by decide) (by decide))
  obtain ⟨b,hb,gb⟩ := x322e ha
  have addr : gpr u 5 + (-48#64) = frameAt s 48 := p.address 48
  rw [fa,addr,data.row,p.pos,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at hb
  have pb := p.later hb.toCursor (by rw [gb,ga]) (by rw [gb,ga]) (by rw [gb,ga])
  cases prior with
  | nil =>
    rw [decide_eq_true (Nat.le_refl _)] at pb
    rw [ite_eq_left (by simp)]
    exact ⟨b,pb.toInReply,by rw [gb,ga,p.ptr],by rw [hb.mem]; exact Changed.refl,
      walk.join hb.cert⟩
  | @cons idx next name names adv slot link more =>
    have := (priorKeep more p.args Changed.refl hi fit).2
    have small : idx < i := by omega
    rw [decide_eq_false (Nat.not_le.mpr small)] at pb
    obtain ⟨c,hc,gc⟩ := x3230 (CertCursor.start (pb.site memberFound))
    have pc := pb.later hc.toCursor (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl)
    obtain ⟨d,hd,gd⟩ := x3237 hc (pc.read 64 8 (by decide) (by decide))
    have e64 : gpr c 5 + (-64#64) = frameAt s 64 := pc.address 64
    rw [e64,hc.mem,hb.mem,p.offset] at gd
    obtain ⟨e,he,ge⟩ := x323b hd
    obtain ⟨f,hf,gf⟩ := x323f he
    have path := pb.later hf.toCursor (by rw [gf,ge,gd,gc]; rfl) (by rw [gf,ge,gd,gc]; rfl)
      (by rw [gf,ge,gd,gc]; rfl)
    have mem := hf.mem.trans hb.mem
    have keyAddr : gpr f 15 = tokenAt j := by
      rw [gf,ge,gd,gc]
      change decoded + (BitVec.ofNat 64 (j+1) <<< (0 : Nat)) + 0#64 = _
      rw [BitVec.shiftLeft_zero,BitVec.add_zero]; rfl
    have point : Doc.Member.Probe s f 0x3245 i idx 128 key :=
      ⟨path.toInReply,ro,by rw [gf,ge,gd,gc,gb,ga]; exact p.ptr,
        by rw [gf,ge,gd,gc,gb,ga]; exact p.table,by rw [gf,ge,gd,gc,gb,ga]; exact p.pos,
        by rw [dword,gf]; rfl,by rw [mem,keyAddr]; exact data.word,by rw [mem]; exact data.row,
        hi,small⟩
    have scan := compareLoop (names := name::names) (j := j) exit invokeCmp cmp point
      (by rw [mem]; exact .cons adv slot link more) fit (by decide) (by decide)
      safe ((walk.join hb.cert).join hf.cert)
    rw [mem] at scan
    exact scan

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.MemberWalk
