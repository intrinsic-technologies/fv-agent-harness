import Harness.Proofs.ProcessTransportProtectedChecksum

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.Fixture JobChannel.Network.TCP Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ}
    {i j n : Nat} {x y : Word} {a b : Bytes} {v : BitVec n}

structure FieldRun (s t : X86.State σ) (x : Word) (a : Bytes) : Prop extends Placed s t x a where
  safe : FlatTrack 0x100060130 s t

theorem putField [Separate σ] (w : PacketStore s t j x v)
    (small : n ≤ 128 := by decide)
    (lo : 0x10002f280 ≤ x.toNat := by decide)
    (hi : x.toNat + n/8 ≤ 0x100060130 := by decide)
    (target : ProtectedOffset j := by decide) : FieldRun s t x (little v) :=
  ⟨placed (ordinaryStore w) small,FlatTrack.store w (w.stableNetwork lo hi target)⟩

theorem FieldRun.before (h : FieldRun t u x a) (p : DepthPath 0 s t i) : FieldRun s u x a :=
  ⟨h.toPlaced.before (ordinaryPath p),(FlatTrack.read (top := 0x100060130) p).join h.safe⟩

theorem FieldRun.after (h : FieldRun s t x a) (p : DepthPath 0 t u i) : FieldRun s u x a :=
  ⟨h.toPlaced.after (ordinaryPath p),h.safe.join (FlatTrack.read (top := 0x100060130) p)⟩

theorem FieldRun.append (fst : FieldRun s t x a) (snd : FieldRun t u y b)
    (adj : y.toNat = x.toNat + a.length) : FieldRun s u x (a ++ b) :=
  ⟨fst.toPlaced.append snd.toPlaced adj,fst.safe.join snd.safe⟩

theorem putPair [Separate σ] (w : Word) (first : PacketStore s t i x (w.extractLsb' 8 8))
    (last : PacketStore t u j y (w.setWidth 8)) (adj : y.toNat = x.toNat+1)
    (lo : 0x10002f280 ≤ x.toNat := by decide)
    (hi : y.toNat + 1 ≤ 0x100060130 := by decide)
    (front : ProtectedOffset i := by decide) (back : ProtectedOffset j := by decide) :
    FieldRun s u x (be16 w.toNat) :=
  ⟨putShort w (ordinaryStore first) (ordinaryStore last) adj,
    (FlatTrack.store first (first.stableNetwork lo (by change x.toNat + 1 ≤ _; omega) front)).join
      (FlatTrack.store last (last.stableNetwork (by omega) hi back))⟩

section
variable [Separate σ]

theorem ipPrefix (p : At s 0x494) (r : TxSpace s) (counter : DataReadable s txCounter 8) :
    ∃ t, At t 0x4d5 ∧ Keep s t [0] ∧ FieldRun s t (txf+12)
      (prefixBytes (gpr s 12) (memLoad s.external txCounter 64)) := by
  have wa := r 12 4 (by decide)
  obtain ⟨a,pa,sa⟩ := packetStore (op := op494 p.wide) p 0x49e (txf+12) (0x450008#32)
    wa (by decide) (pinned494 p.wide) ⟨p.ip,wa⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := (DepthPath.start (top := 0) pa).edit (op := op49e p.wide) 0x4a3 0
    (ipLengthWord (gpr a 12)) (pinned49e p.wide) pa.ip rfl rfl
  have rb := (r.move sa.change).same pb.mem
  have wc := rb 16 1 (by decide)
  obtain ⟨c,pc,sc⟩ := packetStore (op := op4a3 p.wide) pb.toAt 0x4a9 (txf+16)
    ((gpr b 0).extractLsb' 8 8) wc (by decide) (pinned4a3 p.wide) ⟨pb.ip,wc⟩ rfl rfl
  have wd := sc.change.write (rb 17 1 (by decide))
  obtain ⟨d,pd,sd⟩ := packetStore (op := op4a9 p.wide) pc 0x4af (txf+17) ((gpr c 0).setWidth 8)
    wd (by decide) (pinned4a9 p.wide) ⟨pc.ip,wd⟩ rfl rfl
  have first : FieldRun s a (txf+12) [8,0,69,0] := putField sa
  have len : FieldRun b d (txf+16) (be16 (ipLengthWord (gpr s 12)).toNat) := by
    have sd' := sd
    rw [sc.regs] at sd'
    have val := putPair (gpr b 0) sc sd' (by decide)
    rw [gb,sa.regs] at val
    exact val
  have initial := (first.after pb).append len (by decide)
  have rd := r.move initial.delta
  have re := initial.delta.read counter
  obtain ⟨e,pe,ge⟩ := (DepthPath.start (top := 0) pd).edit (op := op4af p.wide) 0x4b6 0
    (memLoad d.external txCounter 64) (pinned4af p.wide) ⟨pd.ip,re⟩ rfl rfl
  have room := rd.same pe.mem
  have wf := room 18 1 (by decide)
  obtain ⟨f,pf,sf⟩ := packetStore (op := op4b6 p.wide) pe.toAt 0x4bc (txf+18)
    ((gpr e 0).extractLsb' 8 8) wf (by decide) (pinned4b6 p.wide) ⟨pe.ip,wf⟩ rfl rfl
  have wg := sf.change.write (room 19 1 (by decide))
  obtain ⟨g,pg,sg⟩ := packetStore (op := op4bc p.wide) pf 0x4c2 (txf+19) ((gpr f 0).setWidth 8)
    wg (by decide) (pinned4bc p.wide) ⟨pf.ip,wg⟩ rfl rfl
  have ident : FieldRun e g (txf+18) (be16 (memLoad s.external txCounter 64).toNat) := by
    have sg' := sg
    rw [sf.regs] at sg'
    have val := putPair (gpr e 0) sf sg' (by decide)
    rw [ge,loadBefore initial.delta txCounter 64 (by decide) (by decide)] at val
    exact val
  have all := (initial.after pe).append ident (by change (txf+18).toNat = (txf+12).toNat+6; decide)
  have wh := all.delta.write (r 20 4 (by decide))
  obtain ⟨h,ph,sh⟩ := packetStore (op := op4c2 p.wide) pg 0x4cc (txf+20) (0x6400040#32)
    wh (by decide) (pinned4c2 p.wide) ⟨pg.ip,wh⟩ rfl rfl
  have wt := sh.change.write (all.delta.write (r 24 2 (by decide)))
  obtain ⟨t,pt,st⟩ := packetStore (op := op4cc p.wide) ph 0x4d5 (txf+24) (0#16)
    wt (by decide) (pinned4cc p.wide) ⟨ph.ip,wt⟩ rfl rfl
  have ctrl : FieldRun g h (txf+20) [64,0,64,6] := putField sh
  have blank : FieldRun h t (txf+24) [0,0] := putField st
  refine ⟨t,pt,?_,(all.append ctrl (by change (txf+20).toNat = (txf+12).toNat+8; decide)).append
    blank (by change (txf+24).toNat = (txf+12).toNat+12; decide)⟩
  intro j free
  simp only [List.mem_singleton] at free
  rw [st.regs,sh.regs,sg.regs,sf.regs,ge]
  simp only [setReg,free,ite_false]
  rw [sd.regs,sc.regs,gb]
  simp only [setReg,free,ite_false,sa.regs]

end

theorem localAddress [Separate σ] (p : At s 0x4d5) (r : TxSpace s)
    (rd : DataReadable s (config+12) 4) :
    let x := memLoad s.external (config+12) 32
    ∃ t, At t 0x4ed ∧ FieldRun s t (txf+26) (be32 x.toNat) ∧
      dword t 9 = x ∧ dword t 0 = x >>> 16 ∧ Keep s t [9,0,1] := by
  let x := memLoad s.external (config+12) 32
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op4d5 p.wide) 0x4dc 9
    (x.setWidth 64) (pinned4d5 p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op4dc p.wide) 0x4df 0
    ((dword a 9).setWidth 64) (pinned4dc p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op4df p.wide) 0x4e2 0
    ((dword b 0 >>> 16).setWidth 64) (pinned4df p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op4e2 p.wide) 0x4e5 1
    ((dword c 9).setWidth 64) (pinned4e2 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op4e5 p.wide) 0x4e7 1
    ((bswapSpec (dword d 1)).setWidth 64) (pinned4e5 p.wide) pd.ip rfl rfl
  have w := r.same pe.mem 26 4 (by decide)
  obtain ⟨t,pt,st⟩ := packetStore (op := op4e7 p.wide) pe.toAt 0x4ed (txf+26) (dword e 1)
    w (by decide) (pinned4e7 p.wide) ⟨pe.ip,w⟩ rfl rfl
  have av : dword a 9 = x := by unfold dword; rw [ga]; exact CoreTransfer.low32 _
  have bv : dword b 0 = x := by unfold dword; rw [gb,av]; exact CoreTransfer.low32 _
  have cv : dword c 9 = x := by
    have same : gpr c 9 = gpr a 9 := by rw [gc,gb]; rfl
    unfold dword
    rw [same]
    exact av
  have dv : dword d 1 = x := by unfold dword; rw [gd,cv]; exact CoreTransfer.low32 _
  have ev : dword e 1 = bswapSpec x := by unfold dword; rw [ge,dv]; exact CoreTransfer.low32 _
  have done := (putField st).before pe
  rw [ev,littleSwap] at done
  refine ⟨t,pt,done,?_,?_,?_⟩
  · unfold dword
    rw [st.regs,ge,gd]
    exact cv
  · unfold dword
    rw [st.regs,ge,gd,gc,bv]
    exact CoreTransfer.low32 _
  · intro k free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [st.regs,ge]
    simp only [setReg,free.2.2,ite_false]
    rw [gd,gc,gb,ga]
    simp only [setReg,free.1,free.2.1,free.2.2,ite_false]

theorem remoteAddress [Separate σ] (p : At s 0x4ed) (r : TxSpace s)
    (rd : DataReadable s (config+16) 4) :
    let x := memLoad s.external (config+16) 32
    ∃ t, At t 0x505 ∧ FieldRun s t (txf+30) (be32 x.toNat) ∧
      dword t 10 = x ∧ dword t 6 = x >>> 16 ∧ Keep s t [10,6,1] := by
  let x := memLoad s.external (config+16) 32
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op4ed p.wide) 0x4f4 10
    (x.setWidth 64) (pinned4ed p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op4f4 p.wide) 0x4f7 6
    ((dword a 10).setWidth 64) (pinned4f4 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op4f7 p.wide) 0x4fa 6
    ((dword b 6 >>> 16).setWidth 64) (pinned4f7 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op4fa p.wide) 0x4fd 1
    ((dword c 10).setWidth 64) (pinned4fa p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op4fd p.wide) 0x4ff 1
    ((bswapSpec (dword d 1)).setWidth 64) (pinned4fd p.wide) pd.ip rfl rfl
  have w := r.same pe.mem 30 4 (by decide)
  obtain ⟨t,pt,st⟩ := packetStore (op := op4ff p.wide) pe.toAt 0x505 (txf+30) (dword e 1)
    w (by decide) (pinned4ff p.wide) ⟨pe.ip,w⟩ rfl rfl
  have av : dword a 10 = x := by unfold dword; rw [ga]; exact CoreTransfer.low32 _
  have bv : dword b 6 = x := by unfold dword; rw [gb,av]; exact CoreTransfer.low32 _
  have cv : dword c 10 = x := by
    have same : gpr c 10 = gpr a 10 := by rw [gc,gb]; rfl
    unfold dword
    rw [same]
    exact av
  have dv : dword d 1 = x := by unfold dword; rw [gd,cv]; exact CoreTransfer.low32 _
  have ev : dword e 1 = bswapSpec x := by unfold dword; rw [ge,dv]; exact CoreTransfer.low32 _
  have done := (putField st).before pe
  rw [ev,littleSwap] at done
  refine ⟨t,pt,done,?_,?_,?_⟩
  · unfold dword
    rw [st.regs,ge,gd]
    exact cv
  · unfold dword
    rw [st.regs,ge,gd,gc,bv]
    exact CoreTransfer.low32 _
  · intro k free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [st.regs,ge]
    simp only [setReg,free.2.2,ite_false]
    rw [gd,gc,gb,ga]
    simp only [setReg,free.1,free.2.1,free.2.2,ite_false]

omit [DataModel σ] in
theorem ipInit (p : At s 0x505) :
    ∃ t, DepthPath 0 s t 0x50e ∧ dword t 7 = 0 ∧ gpr t 8 = -2 ∧ Keep s t [7,8] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op505 p.wide) 0x507 7
    ((dword s 7 ^^^ dword s 7).setWidth 64) (pinned505 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op507 p.wide) 0x50e 8 (-2)
    (pinned507 p.wide) pa.ip rfl rfl
  refine ⟨t,pt,?_,by rw [gt]; rfl,?_⟩
  · unfold dword
    rw [gt,ga]
    change ((dword s 7 ^^^ dword s 7).setWidth 64).setWidth 32 = _
    simp
  · intro k free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,ga]
    simp only [setReg,free.1,free.2,ite_false]

theorem portLoad (p : At s 0x54a) (rd : DataReadable s localPort 2) :
    ∃ t, DepthPath 0 s t 0x555 ∧
      (gpr t 1).setWidth 16 = (memLoad s.external localPort 16).rotateLeft 8 ∧
      Keep s t [1] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := op54a p.wide) 0x551 1
    ((memLoad s.external localPort 16).setWidth 64) (pinned54a p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op551 p.wide) 0x555 1
    (mergeGPR 16 (((gpr a 1).setWidth 16).rotateLeft 8) (gpr a 1))
    (pinned551 p.wide) pa.ip rfl rfl
  refine ⟨t,pt,?_,?_⟩
  · rw [gt,ga]
    simp only [setReg,ite_true,Refine.setWidth_mergeGPR _ _ (Nat.le_refl 16) (by decide),
      BitVec.setWidth_eq]
    simp
  · intro k free
    simp only [List.mem_singleton] at free
    rw [gt,ga]
    simp only [setReg,free,ite_false]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
