import Harness.Proofs.HighDocMemberWriteOps
import Harness.Proofs.HighDocSpaces
import Harness.Proofs.HighDocReject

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

variable [Separate σ]

theorem savePosition (p : Doc.Member.Pending s t 0x32d2 j xs) (walk : CertWalk s t) :
    ∃ u, Doc.Track s u t.external 0x32d6 (Moved s) ∧ Doc.Scan s u j xs ∧ gpr u 10 = values ∧ CertWalk s u := by
  have h := Doc.Track.init p.toInReply (Moved s)
  obtain ⟨u,w⟩ := x32d2 (h.site memberFound) (h.wr (h.address 88) (by decide) (by decide))
  obtain ⟨q,ptr⟩ := h.save w.toPutBlock (h.address 88) (by decide) (by decide) (fun _ h => h)
  have := p.fit
  have := rawAt_nat (i := j) (by omega)
  have := p.args.depth
  have := p.args.localNat 88 (by decide)
  exact ⟨u,q,⟨p.fit,q.diff.bytes p.src (by omega) (by unfold Moved pos SpanAt; intros; omega),
    by rw [w.regs,p.here],by rw [w.regs,p.last],ptr.trans p.here⟩,by rw [w.regs,p.rows],
    walk.join (.one w.cert)⟩

theorem reloadBody (p : Decode.InReply s t 0x32f4 0) (r : Doc.Scan s t k xs)
    (ptr : gpr t 10 = values) (slots : Doc.Member.Slots s t.external n) (len : k + xs.length = n)
    (walk : CertWalk s t) :
    ∃ u, Doc.Core s u 0x3304 n k xs ∧ u.external = t.external ∧ CertWalk s u := by
  obtain ⟨a,ha,ga⟩ := x32f4 (CertCursor.start (p.site memberFound)) (p.read 112 8 (by decide) (by decide))
  have pa := p.later ha.toCursor (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl)
  obtain ⟨b,hb,gb⟩ := x32f8 ha (pa.read 104 8 (by decide) (by decide))
  have pb := p.later hb.toCursor (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  obtain ⟨c,hc,gc⟩ := x32fc hb (pb.read 120 8 (by decide) (by decide))
  have pc := p.later hc.toCursor (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  obtain ⟨u,hu,gu⟩ := x3300 hc (pc.read 56 8 (by decide) (by decide))
  have pu := p.later hu.toCursor (by rw [gu,gc,gb,ga]; rfl) (by rw [gu,gc,gb,ga]; rfl)
    (by rw [gu,gc,gb,ga]; rfl)
  have ru := r.move hu.mem (by rw [gu,gc,gb,ga]; rfl) (by rw [gu,gc,gb,ga]; rfl)
  rw [p.bp] at ga
  rw [pa.bp,ha.mem] at gb
  rw [pb.bp,hb.mem] at gc
  rw [pc.bp,hc.mem] at gu
  refine ⟨u,⟨pu,?_,ru,len⟩,hu.mem,walk.join hu.cert⟩
  exact ⟨by rw [gu,gc,gb,ga]; exact ptr,by rw [gu,gc,gb,ga]; exact slots.base,
    by rw [gu]; exact slots.model,by rw [gu,gc]; exact slots.out,
    by rw [gu,gc,gb]; exact slots.count⟩

theorem reloadEnd (p : Decode.InReply s t 0x3325 0) (r : Doc.Scan s t k xs)
    (ptr : gpr t 10 = values) (slots : Doc.Member.Slots s t.external n) (len : k + xs.length = n)
    (walk : CertWalk s t) :
    ∃ u, Doc.Core s u 0x3335 n k xs ∧ u.external = t.external ∧ CertWalk s u := by
  obtain ⟨a,ha,ga⟩ := x3325 (CertCursor.start (p.site memberFound)) (p.read 112 8 (by decide) (by decide))
  have pa := p.later ha.toCursor (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl)
  obtain ⟨b,hb,gb⟩ := x3329 ha (pa.read 104 8 (by decide) (by decide))
  have pb := p.later hb.toCursor (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  obtain ⟨c,hc,gc⟩ := x332d hb (pb.read 120 8 (by decide) (by decide))
  have pc := p.later hc.toCursor (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  obtain ⟨u,hu,gu⟩ := x3331 hc (pc.read 56 8 (by decide) (by decide))
  have pu := p.later hu.toCursor (by rw [gu,gc,gb,ga]; rfl) (by rw [gu,gc,gb,ga]; rfl)
    (by rw [gu,gc,gb,ga]; rfl)
  have ru := r.move hu.mem (by rw [gu,gc,gb,ga]; rfl) (by rw [gu,gc,gb,ga]; rfl)
  rw [p.bp] at ga
  rw [pa.bp,ha.mem] at gb
  rw [pb.bp,hb.mem] at gc
  rw [pc.bp,hc.mem] at gu
  refine ⟨u,⟨pu,?_,ru,len⟩,hu.mem,walk.join hu.cert⟩
  exact ⟨by rw [gu,gc,gb,ga]; exact ptr,by rw [gu,gc,gb,ga]; exact slots.base,
    by rw [gu]; exact slots.model,by rw [gu,gc]; exact slots.out,
    by rw [gu,gc,gb]; exact slots.count⟩

variable [StackModel σ]

theorem afterColon (ro : Constants s.external) (p : Decode.InReply s t 0x32e8 0)
    (r : Doc.Scan s t k (58::xs)) (ptr : gpr t 10 = values) (slots : Doc.Member.Slots s t.external n)
    (len : k + (58::xs).length = n) (walk : CertWalk s t) :
    ∃ u, Doc.Core s u 0x3335 n (n-(ws xs).length) (ws xs) ∧
      Changed t.external u.external (Moved s) ∧ CertWalk s u := by
  obtain ⟨a,ha,ga⟩ := x32e8 (CertCursor.start (p.site memberFound))
  have pa := (Doc.Track.init p (Moved s)).later ha.toCursor (by rw [ga]; rfl)
    (by rw [ga]; rfl) (by rw [ga]; rfl)
  obtain ⟨b,w⟩ := x32eb (pa.site memberFound) (pa.wr (pa.address 88) (by decide) (by decide))
  obtain ⟨pb,rb,keep⟩ := Doc.consume p r ha.toCursor (by rw [ga]; rfl)
    (by intro j ne; rw [ga,setReg,ite_eq_right ne]) w.toPutBlock
  obtain ⟨c,hc,gc,fc⟩ := x32ef (CertCursor.start (pb.site memberFound))
  obtain ⟨d,hd,gd⟩ := x32f2 hc
  rw [fc] at hd
  have pd := pb.later hd.toCursor (by rw [gd,gc]) (by rw [gd,gc]) (by rw [gd,gc])
  have rd := rb.move hd.mem (by rw [gd,gc]) (by rw [gd,gc])
  have row : gpr d 10 = values := by rw [gd,gc,keep 10 (by decide),ptr]
  have saved := slots.move p.args pd.diff
  have wd := ((walk.join ha.cert).join (.one w.cert)).join hd.cert
  rw [List.length_cons] at len
  have lng : k+1+xs.length = n := by omega
  cases xs with
  | nil =>
    rw [rb.eq,decide_eq_false (Nat.lt_irrefl _)] at pd
    obtain ⟨u,pu,mem,wu⟩ := MemberWalk.reloadEnd pd.toInReply rd row saved lng wd
    have eq : n - (ws []).length = k+1 := by rw [← lng]; rfl
    rw [eq]
    exact ⟨u,pu,by rw [mem]; exact pd.diff,wu⟩
  | cons z xs =>
    rw [decide_eq_true rb.less] at pd
    obtain ⟨e,pe,mem,we⟩ := MemberWalk.reloadBody pd.toInReply rd row saved lng wd
    obtain ⟨u,pu,wu⟩ := Checked.skipMember ro pe.toInReply pe.cursor we
    have regs := pe.regs.move (u := u) (by
      intro j eq
      rcases eq with rfl|rfl|rfl|rfl|rfl <;> exact pu.stable _ (by decide) (by decide) (by decide))
    have eq : n - (ws (z::xs)).length = skip (k+1) (z::xs) := by rw [← lng]; rfl
    rw [eq]
    exact ⟨u,⟨pu.toInReply,regs,pu.cursor,skip_len.trans lng⟩,
      pd.diff.trans (by rw [← mem]; exact pu.diff),wu⟩

def BeforeKeyColon (s : X86.State σ) (m : σ) (j : Nat) (xs : Bytes) : Prop :=
  if xs = [] then ∃ u, ReplyDone s u [] ∧ CertWalk s u else
    ∃ u, Doc.Track s u m 0x32d6 (Moved s) ∧ Doc.Scan s u j xs ∧ gpr u 10 = values ∧ CertWalk s u

theorem spaces (exit : HighEpilogue) (ro : Constants s.external) (p : Doc.Member.Pending s t 0x32b3 j xs)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    BeforeKeyColon s t.external (skip j xs) (ws xs) := by
  induction xs generalizing j t with
  | nil =>
    obtain ⟨a,ha,ga,fa⟩ := x32b3 (CertCursor.start (p.site memberFound))
    obtain ⟨u,hu,gu⟩ := x32b6 ha
    rw [fa,p.here,p.last,List.length_nil,Nat.add_zero,beq_self_eq_true] at hu
    have q := p.later hu.toCursor (by rw [gu,ga]) (by rw [gu,ga]) (by rw [gu,ga])
    rw [BeforeKeyColon,ite_eq_left (show ws [] = [] from rfl)]
    exact Checked.reject q exit safe (walk.join hu.cert)
  | cons b xs ih =>
    obtain ⟨a,ha,ga,fa⟩ := x32b3 (CertCursor.start (p.site memberFound))
    obtain ⟨c,hc,gc⟩ := x32b6 ha
    have ne : gpr t 0 ≠ gpr t 9 := by
      rw [p.here,p.last]
      exact rawAt_ne (by rw [List.length_cons]; omega) p.fit
    rw [fa,beq_eq_false_iff_ne.mpr ne] at hc
    have pc := p.same hc.toCursor (by rw [gc,ga]) (fun j _ _ _ => by rw [gc,ga])
    obtain ⟨d,hd,gd⟩ := x32bc hc pc.byteAt.1
    rw [pc.byteAt.2] at gd
    obtain ⟨e,he,ge⟩ := x32bf hd
    obtain ⟨f,hf,gf⟩ := x32c2 he
    have addr : gpr f 2 + (gpr f 1 <<< (0 : Nat)) + 0 = spaceAt b := by
      rw [gf,ge,gd]; exact spaceAddr b
    have cf : Constants f.external := hf.mem.symm ▸ p.constants ro
    obtain ⟨g,hg,gg,fg⟩ := x32c9 hf (by rw [addr]; exact spaceRd cf b)
    obtain ⟨h,hh,gh⟩ := x32cd hg
    rw [fg,addr,spaceTest cf,Bool.not_not] at hh
    have fixed : Doc.Stable t h 2 1 := by
      intro l h0 h2 h1
      simp only [gh,gg,gf,ge,gd,gc,ga,setReg,ite_eq_right h0,ite_eq_right h2,ite_eq_right h1]
    have inc : gpr h 0 = gpr t 0 + 1 := by rw [gh,gg,gf,ge,gd,gc,ga]; rfl
    by_cases yes : whitespace b = true
    · rw [yes] at hh
      obtain ⟨k,w⟩ := skip_cons (j := j) (xs := xs) yes
      rw [k,w,← hh.mem]
      exact ih (p.next hh.toCursor inc fixed) (walk.join hh.cert)
    rw [Bool.eq_false_iff.mpr yes] at hh
    obtain ⟨u,hu,gu⟩ := x32cf hh
    have q := p.same hu.toCursor (by rw [gu,inc]; exact BitVec.add_sub_cancel _ _)
      (by intro l h0 h2 h1; rw [gu,setReg,ite_eq_right h0]; exact fixed l h0 h2 h1)
    obtain ⟨k,w⟩ := skip_stop (j := j) (xs := xs) yes
    rw [k,w,BeforeKeyColon,ite_eq_right (by simp),← hu.mem]
    exact savePosition q (walk.join hu.cert)

theorem beforeColon (exit : HighEpilogue) (ro : Constants s.external) (p : Decode.InReply s t 0x329b 0)
    (r : Doc.Scan s t k tail) (ptr : gpr t 10 = values)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    BeforeKeyColon s t.external (skip k tail) (ws tail) := by
  obtain ⟨a,ha,ga,fa⟩ := x329b (CertCursor.start (p.site memberFound))
  obtain ⟨c,hc,gc⟩ := x329e ha
  rw [fa] at hc
  have pc := p.later hc.toCursor (by rw [gc,ga]) (by rw [gc,ga]) (by rw [gc,ga])
  have rc := r.move hc.mem (by rw [gc,ga]) (by rw [gc,ga])
  cases tail with
  | nil =>
    rw [r.eq,decide_eq_false (Nat.lt_irrefl _)] at pc
    obtain ⟨d,hd,gd,fd⟩ := x32d6 (CertCursor.start (pc.site memberFound))
    obtain ⟨e,he,ge⟩ := x32d9 hd
    rw [fd,rc.eq,beq_self_eq_true] at he
    rw [BeforeKeyColon,ite_eq_left (show ws [] = [] from rfl)]
    exact Checked.reject (pc.later he.toCursor (by rw [ge,gd]) (by rw [ge,gd]) (by rw [ge,gd]))
      exit safe ((walk.join hc.cert).join he.cert)
  | cons b xs =>
    rw [decide_eq_true r.less] at pc
    obtain ⟨d,hd,gd⟩ := x32a0 (CertCursor.start (pc.site memberFound)) (rc.rd pc)
    rw [rc.byte] at gd
    obtain ⟨e,he,ge⟩ := x32a3 hd
    have addr : gpr e 2 + (gpr e 1 <<< (0 : Nat)) + 0 = spaceAt b := by
      rw [ge,gd]; exact spaceAddr b
    have ce : Constants e.external := he.mem.symm ▸ pc.constants ro
    obtain ⟨f,hf,gf,ff⟩ := x32aa he (by rw [addr]; exact spaceRd ce b)
    obtain ⟨g,hg,gg⟩ := x32ae hf
    rw [ff,addr,spaceTest ce] at hg
    have fixed : Doc.Stable c g 2 1 := by
      intro l h0 h2 h1
      simp only [gg,gf,ge,gd,setReg,ite_eq_right h2,ite_eq_right h1]
    have q := Doc.Member.pending pc rc (by rw [gc,ga,ptr])
    by_cases yes : whitespace b = true
    · rw [yes] at hg
      obtain ⟨u,hu,gu⟩ := x32b0 hg
      have qu := q.next hu.toCursor (by rw [gu,gg,gf,ge,gd]; rfl)
        (by intro l h0 h2 h1; rw [gu,setReg,ite_eq_right h0]; exact fixed l h0 h2 h1)
      obtain ⟨j,w⟩ := skip_cons (j := k) (xs := xs) yes
      rw [j,w,← hc.mem,← hu.mem]
      exact MemberWalk.spaces exit ro qu safe ((walk.join hc.cert).join hu.cert)
    rw [Bool.eq_false_iff.mpr yes] at hg
    have qg := q.same hg.toCursor (by rw [gg,gf,ge,gd]; rfl) fixed
    obtain ⟨j,w⟩ := skip_stop (j := k) (xs := xs) yes
    rw [j,w,BeforeKeyColon,ite_eq_right (by simp),← hc.mem,← hg.mem]
    exact savePosition qg ((walk.join hc.cert).join hg.cert)

theorem colon (exit : HighEpilogue) (ro : Constants s.external) (p : Decode.InReply s t 0x329b 0)
    (r : Doc.Scan s t k tail) (ptr : gpr t 10 = values) (slots : Doc.Member.Slots s t.external n)
    (len : k + tail.length = n) (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    match ws tail with
    | 58::xs => ∃ u, Doc.Core s u 0x3335 n (n-(ws xs).length) (ws xs) ∧
        Changed t.external u.external (Moved s) ∧ CertWalk s u
    | _ => ∃ u, ReplyDone s u [] ∧ CertWalk s u := by
  have h := MemberWalk.beforeColon exit ro p r ptr safe walk
  have size : skip k tail + (ws tail).length = n := skip_len.trans len
  cases eq : ws tail with
  | nil =>
    rw [eq,BeforeKeyColon,ite_eq_left rfl] at h
    exact h
  | cons b xs =>
    rw [eq,BeforeKeyColon,ite_eq_right (by simp)] at h
    rw [eq] at size
    obtain ⟨a,pa,ra,rows,wa⟩ := h
    obtain ⟨c,hc,gc,fc⟩ := x32d6 (CertCursor.start (pa.site memberFound))
    obtain ⟨d,hd,gd⟩ := x32d9 hc
    rw [fc,beq_eq_false_iff_ne.mpr ra.neq] at hd
    have pd := pa.later hd.toCursor (by rw [gd,gc]) (by rw [gd,gc]) (by rw [gd,gc])
    have rd := ra.move hd.mem (by rw [gd,gc]) (by rw [gd,gc])
    obtain ⟨e,he,ge,fe⟩ := x32df hd (rd.rd pd.toInReply)
    obtain ⟨f,hf,gf⟩ := x32e2 he
    rw [fe,rd.byte] at hf
    have pf := pa.later hf.toCursor (by rw [gf,ge,gd,gc]) (by rw [gf,ge,gd,gc]) (by rw [gf,ge,gd,gc])
    by_cases yes : b = 58
    · subst b
      change Doc.Track s f t.external 0x32e8 (Moved s) at pf
      have rf := ra.move hf.mem (by rw [gf,ge,gd,gc]) (by rw [gf,ge,gd,gc])
      obtain ⟨u,pu,ch,wu⟩ := MemberWalk.afterColon ro pf.toInReply rf (by rw [gf,ge,gd,gc,rows])
        (slots.move p.args pf.diff) size (wa.join hf.cert)
      exact ⟨u,pu,pf.diff.trans ch,wu⟩
    have ne : b.toBitVec ≠ 0x3a := fun eq => yes (UInt8.toBitVec_inj.mp eq)
    rw [beq_eq_false_iff_ne.mpr ne] at pf
    split
    · rename_i hEq
      exact False.elim (yes (List.cons.inj hEq).1)
    exact Checked.reject pf.toInReply exit safe (wa.join hf.cert)

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.MemberWalk
