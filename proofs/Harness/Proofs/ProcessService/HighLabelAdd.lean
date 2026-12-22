import Harness.Proofs.ProcessService.HighLabelCapacity

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
namespace Insert
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  [Separate σ] {s t ancestor : X86.State σ} {num size tag id data : Nat} {xs ys : Bytes}

theorem addStores (p : StageReady s t ancestor 0x4951 size tag id data xs ys)
    (h : AddArgs s ancestor num size tag id data xs ys) (row : num < 8)
    (path : CertWalk s t) :
    ∃ u, Callee s u 0x4979 (AddWrites ancestor num) ∧
      Added ancestor u.external num size tag id data xs ys ∧ CertWalk s u := by
  have := h.parent.depth
  have := h.parent.room.2
  have := h.parent.localNat 480 (by decide)
  have := h.parent.localNat 476 (by decide)
  have := h.parent.recordNat row (k := 0) (by decide)
  have addr : gpr t 3 + 0 = frameAt ancestor 480 := by
    rw [p.batch,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]
  obtain ⟨a,ha,ga⟩ := x4951 (CertCursor.start (p.site stageFound))
    (by rw [addr]; exact p.loaded.read (.inr (.inl (by omega))))
  rw [addr,h.countNow p.toCallee,u32_widen (by omega)] at ga
  have count : gpr a 6 = BitVec.ofNat 64 num := by rw [ga]; rfl
  obtain ⟨b,hb,gb⟩ := x4953 ha
  rw [count,rowStep,u32_narrow] at gb
  have pb : Callee s b 0x4956 (AddWrites ancestor num) :=
    (p.toCallee.later hb.toCursor (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)).widen (by simp [Nowhere])
  have batch : gpr b 3 = frameAt ancestor 480 := by rw [gb,ga]; exact p.batch
  have ea0 : gpr b 3 + 0 = frameAt ancestor 480 := by rw [gb,ga]; exact addr
  have loc0 : ∀ j, SpanAt (frameAt ancestor 480) 4 j → AddWrites ancestor num j :=
    by intro j w; left; unfold SpanAt at *; omega
  obtain ⟨t0,w0⟩ := x4956 (pb.site stageFound)
    (by rw [ea0]; exact pb.loaded.write (h.slotArea row loc0))
  rw [ea0] at w0
  obtain ⟨p0,v0⟩ := h.stageWord row pb loc0 w0.toPutBlock (k := num+1) (by rw [dword,gb]; exact low32 _)
  have val : gpr t0 6 = BitVec.ofNat 64 num := by rw [w0.regs,gb]; exact count
  obtain ⟨c,hc,gc⟩ := x4958 (CertCursor.start (p0.site stageFound))
  rw [val,show (0 : Word) = 0#64 from rfl,rowAddress] at gc
  have pc := p0.later hc.toCursor (by rw [gc]; rfl) (by rw [gc]; rfl)
  have base : gpr c 3 = frameAt ancestor 480 := by rw [gc,w0.regs]; exact batch
  have off : gpr c 6 = rowIndex num := by rw [gc]; rfl
  have ea1 : gpr c 3 + (gpr c 6 <<< (2 : Nat)) + 8 = recordAt ancestor num 0 := by
    rw [base,off]; exact recordOffset 8 rfl
  have loc1 : ∀ j, SpanAt (recordAt ancestor num 0) 4 j → AddWrites ancestor num j := by
    have := h.parent.recordNat row (k := 0) (by decide)
    intro j w; right; unfold SpanAt at *; omega
  obtain ⟨t1,w1⟩ := x495c (pc.site stageFound)
    (by rw [ea1]; exact pc.loaded.write (h.slotArea row loc1))
  rw [ea1] at w1
  obtain ⟨p1,v1⟩ := h.stageWord row pc loc1 w1.toPutBlock (k := tag)
    (by rw [dword,gc,w0.regs,gb,ga]; exact p.tagReg)
  have ea2 : gpr t1 3 + (gpr t1 6 <<< (2 : Nat)) + 12 = recordAt ancestor num 4 := by
    rw [w1.regs,base,off]; exact recordOffset 12 rfl
  have loc2 : ∀ j, SpanAt (recordAt ancestor num 4) 4 j → AddWrites ancestor num j := by
    have := h.parent.recordNat row (k := 4) (by decide)
    intro j w; right; unfold SpanAt at *; omega
  obtain ⟨t2,w2⟩ := x4961 (p1.site stageFound)
    (by rw [ea2]; exact p1.loaded.write (h.slotArea row loc2))
  rw [ea2] at w2
  obtain ⟨p2,v2⟩ := h.stageWord row p1 loc2 w2.toPutBlock (k := id)
    (by rw [dword,w1.regs,gc,w0.regs,gb,ga]; exact p.ident)
  have ea3 : gpr t2 3 + (gpr t2 6 <<< (2 : Nat)) + 16 = recordAt ancestor num 8 := by
    rw [w2.regs,w1.regs,base,off]; exact recordOffset 16 rfl
  have loc3 : ∀ j, SpanAt (recordAt ancestor num 8) 4 j → AddWrites ancestor num j := by
    have := h.parent.recordNat row (k := 8) (by decide)
    intro j w; right; unfold SpanAt at *; omega
  obtain ⟨t3,w3⟩ := x4966 (p2.site stageFound)
    (by rw [ea3]; exact p2.loaded.write (h.slotArea row loc3))
  rw [ea3] at w3
  obtain ⟨p3,v3⟩ := h.stageWord row p2 loc3 w3.toPutBlock (k := data)
    (by rw [dword,w2.regs,w1.regs,gc,w0.regs,gb,ga]; exact p.payload)
  have ea4 : gpr t3 3 + (gpr t3 6 <<< (2 : Nat)) + 20 = recordAt ancestor num 12 := by
    rw [w3.regs,w2.regs,w1.regs,base,off]; exact recordOffset 20 rfl
  have loc4 : ∀ j, SpanAt (recordAt ancestor num 12) 4 j → AddWrites ancestor num j := by
    have := h.parent.recordNat row (k := 12) (by decide)
    intro j w; right; unfold SpanAt at *; omega
  obtain ⟨t4,w4⟩ := x496b (p3.site stageFound)
    (by rw [ea4]; exact p3.loaded.write (h.slotArea row loc4))
  rw [ea4] at w4
  obtain ⟨p4,v4⟩ := h.stageWord row p3 loc4 w4.toPutBlock (k := xs.length)
    (by rw [dword,w3.regs,w2.regs,w1.regs,gc,w0.regs,gb,ga]; exact p.keyLen)
  have ea5 : gpr t4 3 + (gpr t4 6 <<< (2 : Nat)) + 24 = recordAt ancestor num 16 := by
    rw [w4.regs,w3.regs,w2.regs,w1.regs,base,off]; exact recordOffset 24 rfl
  have loc5 : ∀ j, SpanAt (recordAt ancestor num 16) 4 j → AddWrites ancestor num j := by
    have := h.parent.recordNat row (k := 16) (by decide)
    intro j w; right; unfold SpanAt at *; omega
  obtain ⟨t5,w5⟩ := x496f (p4.site stageFound)
    (by rw [ea5]; exact p4.loaded.write (h.slotArea row loc5))
  rw [ea5] at w5
  obtain ⟨p5,v5⟩ := h.stageWord row p4 loc5 w5.toPutBlock (k := ys.length)
    (by rw [dword,w4.regs,w3.regs,w2.regs,w1.regs,gc,w0.regs,gb,ga]; exact p.valLen)

  obtain ⟨d,hd,gd⟩ := x4974 (CertCursor.start (p5.site stageFound))
  have amount : dword t5 1 = BitVec.ofNat 32 (added id xs ys) := by
    rw [dword,w5.regs,w4.regs,w3.regs,w2.regs,w1.regs,gc,w0.regs,gb,ga]; exact p.stageSize
  have old : dword t5 2 = BitVec.ofNat 32 size := by
    rw [dword,w5.regs,w4.regs,w3.regs,w2.regs,w1.regs,gc,w0.regs,gb,ga]; exact p.oldSize
  rw [old,amount,BitVec.add_comm,← BitVec.ofNat_add] at gd
  have pd := p5.later hd.toCursor (by rw [gd]; rfl) (by rw [gd]; rfl)
  have ea6 : gpr d 3 + 4 = frameAt ancestor 476 := by
    rw [gd,w5.regs,w4.regs,w3.regs,w2.regs,w1.regs]
    change gpr c 3 + 4 = _
    rw [base,sizeSlot]
  have loc6 : ∀ j, SpanAt (frameAt ancestor 476) 4 j → AddWrites ancestor num j :=
    by intro j w; left; unfold SpanAt at *; omega
  obtain ⟨u,w6⟩ := x4976 (pd.site stageFound)
    (by rw [ea6]; exact pd.loaded.write (h.slotArea row loc6))
  rw [ea6] at w6
  obtain ⟨pu,v6⟩ := h.stageWord row pd loc6 w6.toPutBlock (k := size + added id xs ys)
    (by rw [dword,gd]; exact low32 _)
  rw [hc.mem] at v1
  rw [hd.mem] at v6
  have first : CertWalk s c := path.join (hb.cert.join (.cons w0.cert hc.cert))
  have rowPath : CertWalk c t5 :=
    .cons w1.cert (.cons w2.cert (.cons w3.cert (.cons w4.cert (.one w5.cert))))
  exact ⟨u,pu,addedFields h.parent row v0 v1 v2 v3 v4 v5 v6,
    first.join (rowPath.join (hd.cert.join (.one w6.cert)))⟩

variable [StackModel σ]

theorem addSuccess (p : StageReady s t ancestor 0x4951 size tag id data xs ys)
    (h : AddArgs s ancestor num size tag id data xs ys)
    (row : num < 8) (cap : size + added id xs ys ≤ 1048576)
    (path : CertWalk s t) (safe : SafeReturn (stackTop s)) :
    ∃ u, AddSuccess s u ancestor num size tag id data xs ys ∧ CertWalk s u := by
  obtain ⟨a,pa,fields,writes⟩ := addStores p h row path
  obtain ⟨b,hb,gb⟩ := x4979 (CertCursor.start (pa.site stageFound))
  have pb := pa.later hb.toCursor (by rw [gb]; rfl) (by rw [gb]; rfl)
  have off : ∀ j, (stackPtr s).toNat ≤ j+48 → j < (stackPtr s).toNat+8 →
      ¬ AddWrites ancestor num j := by
    intro j _ hi w
    have := h.aboveBatch j row w
    omega
  obtain ⟨u,r,d,cert⟩ := addReturn (n := 1) pb (writes.join hb.cert) safe off
    (by rw [dword,gb]; rfl) (by decide)
  have keep : ∀ j, 0x1008a7750 ≤ j → j < 0x100de7770 →
      ¬ (Spills s 9 j ∨ AddWrites ancestor num j) := by
    have := h.room.1
    intro j lo hi w
    rcases w with w | w
    · unfold Spills at w; omega
    · have := h.aboveBatch j row w; omega
  refine ⟨u,⟨?_,d,(r.mem.trans hb.mem).symm ▸ fields,?_,h.payload.transport d keep,row,cap⟩,cert⟩
  · rw [r.mem]; exact r
  · have name := h.name
    split at name
    · next z => rw [ite_eq_left z]; exact name
    · next nz => rw [ite_eq_right nz]; exact name.transport d keep

end Insert

theorem highAdd : HighAdd := by
  intro σ pm bind tr ev mm dm sep sm s ancestor num size tag id data xs ys site h safe
  have guard := Insert.addGuard site h safe
  split at guard
  · next full =>
    rw [ite_eq_right (fun h => by omega)]
    exact guard
  · next ok =>
    have := h.count
    have row : num < 8 := by omega
    obtain ⟨t,p,src,entered⟩ := guard
    obtain ⟨v,pv,keyLen,valLen,zero,measured⟩ := Insert.addLengths p h src entered
    obtain ⟨w,pw,key,payload,amt,z,sized⟩ := Insert.addAmount pv h keyLen valLen zero measured
    have cap := Insert.addCapacity pw h key payload amt z sized safe
    split at cap
    · next valid =>
      rw [ite_eq_left ⟨row,valid⟩]
      obtain ⟨q,pq,checked⟩ := cap
      exact Insert.addSuccess pq h row valid checked safe
    · next invalid =>
      rw [ite_eq_right (fun h => invalid h.2)]
      exact cap

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
