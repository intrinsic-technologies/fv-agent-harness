import Kernel.Proofs.SlotStackCopy
import Kernel.Proofs.HighCertPublicTrack
import Kernel.Proofs.HighCertPublicCopy
import Kernel.Proofs.SlotStackMemcpy

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

section Copy
variable {w : InitialWorld} {s ret dst d src a : Addr} {x y : View} {n i : Nat}
variable {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem HighCopy.copy_cycle_tameP (h : SlotModel.HighCopy.Caller s ret dst d src a n x)
    (rd : Direct.HighCopy.Stable D a n) (wr : Direct.HighCopy.Stable D d n)
    (log : Direct.HighCopy.Log J x.ram d a n)
    (offA : C → ∀ k, k < n → ¬ Kernel.Spec.PageTable.privatePage.contains (a + bump k))
    (offD : C → ∀ k, k < n → ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k))
    (away : ∀ k, k < n → ¬ K (d + bump k)) (kfree : ∀ p, K p → ¬ KStack p)
    (keyA : HighCert.OffKey w a n) (keyD : HighCert.OffKey w d n)
    (hi : i < n) (loop : Direct.HighCopy.Loop x s dst d a n i y) :
    HighCert.ATrackTP w C K D J 5 y (Direct.HighCopy.Loop x s dst d a n (i+1)) := by
  have pc : y.pc = 0x206e70 := loop.pc.trans (by simp [Direct.PrepCopy.next,Nat.ne_of_lt hi])
  have idx : y.regs[1] = bump i := loop.idx.trans (ite_eq_right (by omega))
  have source := (loop.regs 6 (by decide) (by decide)).trans h.srcReg
  have inp := h.input (by omega)
  have out := h.area (by omega)
  apply HighCert.ATrackTP.atPc pc
  refine HighCert.ATrackTP.memory (HighCert.ip206e70 (a+bump i) (rd i hi))
    (Direct.HighCert.Form.read8_public _ _ (keyA.sub i 1 (by omega)))
    (fun c z => _root_.Kernel.Proofs.Direct.SlotModel.SysTransition.read8_private _ _ _ z
      (Direct.HighCopy.one_private (offA c i hi)))
    rfl ?_ ?_ ?_ (tame_pc (by decide) mxField_rfl) fun _ => ?_
  · direct_regs [HighCert.Form.read8,source,idx]
    exact (inp.keep loop.mem.present).sub i 1 hi
  · intro _ _ _ mem
    cases mem
  · intro _ _ _ mem
    cases mem
  direct_regs [HighCert.Form.read8]
  refine HighCert.ATrackTP.memory (HighCert.ip206e74 (d+bump i) (wr i hi))
    (SlotModel.HighCert.Form.store8X_public _ _ _ (keyD.sub i 1 (by omega)))
    (fun c z => _root_.Kernel.Proofs.Direct.SlotModel.SlotModel.SysTransition.store8X_private
      _ _ _ _ z (Direct.HighCopy.one_private (offD c i hi)))
    rfl ?_ ?_ ?_ (tame_pc (by decide) mxField_rfl) fun _ => ?_
  · direct_regs [HighCert.Form.store8X,loop.ptr,idx]
    exact (out.keep loop.mem.present).sub i 1 hi
  · intro _ p v mem _
    revert mem
    try delta HighCert.Form.store8X
    try delta Direct.HighCert.Form.store8X
    simp [View.reg,Direct.Form.operandReg,gprNumber,rexR]
    intro mem
    obtain ⟨rfl,get⟩ := Direct.HighCopy.copy_log loop hi (inp.present i hi) mem
    exact log i hi v get
  · intro _ p v mem
    revert mem
    try delta HighCert.Form.store8X
    try delta Direct.HighCert.Form.store8X
    simp [View.reg,Direct.Form.operandReg,gprNumber,rexR]
    intro mem
    obtain ⟨rfl,_⟩ := Direct.HighCopy.copy_log loop hi (inp.present i hi) mem
    exact away i hi
  · try delta HighCert.Form.store8X
    try delta Direct.HighCert.Form.store8X
    direct_regs [View.reg,Direct.Form.operandReg,gprNumber,rexR]
    exact HighCert.ATrackTP.ofStack
      (Local.Kernel.Proofs.Direct.SlotModel.HighCopy.copy_tail (h.buffers (by omega)) h.bound hi loop)
      kfree

theorem HighCopy.memcpy_tameP (h : SlotModel.HighCopy.Caller s ret dst d src a n x)
    (rd : Direct.HighCopy.Stable D a n) (wr : Direct.HighCopy.Stable D d n)
    (log : Direct.HighCopy.Log J x.ram d a n)
    (offA : C → ∀ k, k < n → ¬ Kernel.Spec.PageTable.privatePage.contains (a + bump k))
    (offD : C → ∀ k, k < n → ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k))
    (away : ∀ k, k < n → ¬ K (d + bump k)) (kfree : ∀ p, K p → ¬ KStack p)
    (keyA : HighCert.OffKey w a n) (keyD : HighCert.OffKey w d n)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 16 ≤ 0x1240000) :
    HighCert.ATrackTP w C K D J (Direct.HighCopy.cost n) x (Direct.HighCopy.Post s ret dst d a n x) :=
  (HighCert.ATrackTP.ofStack (HighCopy.copy_start_highK h lo hi) kfree).bind fun _ start =>
    (HighCert.ATrackTP.iterate (Direct.HighCopy.Loop x s dst d a n)
      (fun lt => HighCopy.copy_cycle_tameP h rd wr log offA offD away kfree keyA keyD lt)
      n (Nat.zero_add n) start).bind fun _ done =>
        HighCert.ATrackTP.ofStack
          (Local.Kernel.Proofs.Direct.SlotModel.HighCopy.copy_restore h.stack h.target h.disjoint
            h.fetch h.len done) kfree

end Copy

section Bulk
variable {w : InitialWorld} {m : Ram} {wr : Bool} {i : Fin 16} {va k q len s ret dst src p d a : Addr}
variable {j n : Nat} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {x y z : View}

theorem UserCopy.Bulk.Calling.invokeTameP (c : SlotModel.UserCopy.Bulk.Calling wr s dst src len p x y)
    (h : SlotModel.UserCopy.Bulk.Transfer D J wr s dst src len p d a x)
    (offA : C → ∀ k, k < Direct.UserCopy.Bulk.count wr dst src len →
      ¬ Kernel.Spec.PageTable.privatePage.contains (a + bump k))
    (offD : C → ∀ k, k < Direct.UserCopy.Bulk.count wr dst src len →
      ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k))
    (away : ∀ k, k < Direct.UserCopy.Bulk.count wr dst src len → ¬ K (d + bump k))
    (kfree : ∀ p, K p → ¬ KStack p)
    (keyA : HighCert.OffKey w a (Direct.UserCopy.Bulk.count wr dst src len))
    (keyD : HighCert.OffKey w d (Direct.UserCopy.Bulk.count wr dst src len))
    (lo : 0x1220000 ≤ (s-16).toNat) (hi : (s-16).toNat + 16 ≤ 0x1240000) :
    HighCert.ATrackTP w C K D J (Direct.HighCopy.cost (Direct.UserCopy.Bulk.count wr dst src len)) y
      (Direct.HighCopy.Post (s-16) (Direct.UserCopy.Bulk.memcpyRet wr)
        (Direct.UserCopy.Bulk.outArg wr dst p) d a (Direct.UserCopy.Bulk.count wr dst src len) y) := by
  obtain ⟨_,call⟩ := c.atCall
  refine HighCopy.memcpy_tameP ⟨call.toArgs,?_,?_,?_,fun _ => h.out,fun _ => h.apart⟩
    h.source h.dest ?_ offA offD away kfree keyA keyD lo hi
  · exact fun _ => h.read.frame (c.frame.mono (Direct.UserCopy.Bulk.separate_off h.spill))
  · exact fun _ => h.write.frame (c.frame.mono (Direct.UserCopy.Bulk.separate_off h.out))
  · intro _
    have sp := h.spill
    unfold Separate at *
    omega
  · intro k hk b e
    apply h.log k hk b
    rw [← c.frame _ (Direct.UserCopy.Bulk.separate_off h.spill _ (h.read.window k hk))]
    exact e

theorem UserCopy.Bulk.cycleTameP (h : SlotModel.UserCopy.Bulk.Head m wr i s dst src len x)
    (ne : len ≠ 0) (pa : Direct.UserMap.translatePA m i (Direct.UserCopy.Bulk.vaOf wr dst src) = p)
    (high : 2^32 ≤ p.toNat) (t : SlotModel.UserCopy.Bulk.Transfer D J wr s dst src len p d a x)
    (offA : C → ∀ k, k < Direct.UserCopy.Bulk.count wr dst src len →
      ¬ Kernel.Spec.PageTable.privatePage.contains (a + bump k))
    (offD : C → ∀ k, k < Direct.UserCopy.Bulk.count wr dst src len →
      ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k))
    (away : ∀ k, k < Direct.UserCopy.Bulk.count wr dst src len → ¬ K (d + bump k))
    (kfree : ∀ p, K p → ¬ KStack p)
    (keyA : HighCert.OffKey w a (Direct.UserCopy.Bulk.count wr dst src len))
    (keyD : HighCert.OffKey w d (Direct.UserCopy.Bulk.count wr dst src len)) :
    HighCert.ATrackTP w C K D J (Direct.UserCopy.Bulk.cycleCost m i (Direct.UserCopy.Bulk.vaOf wr dst src) len)
      x (Direct.UserCopy.Bulk.Step wr s dst src len d a x) := by
  have dlo := h.data.lo
  have dhi := h.data.hi
  have s16 : (s-16).toNat + 16 = s.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
    omega
  unfold Direct.UserCopy.Bulk.cycleCost
  refine (HighCert.ATrackTP.ofStack (UserCopy.Bulk.prepare h ne pa high) kfree).bind ?_
  intro y c
  refine (UserCopy.Bulk.Calling.invokeTameP c t offA offD away kfree keyA keyD (by omega) (by omega)).bind ?_
  intro z post
  obtain ⟨_,call⟩ := c.atCall
  have nz : p ≠ 0 := by intro eq; simp [eq] at high
  exact HighCert.ATrackTP.ofStack
    ((UserCopy.Bulk.advance (call.resume post) nz).weaken fun _ r => c.step t post r) kfree

theorem UserCopy.Bulk.Progress.runTameP
    (g : Direct.UserCopy.Bulk.Progress wr i va k q len s ret x j y)
    (h : SlotModel.UserCopy.Bulk.Request m wr i va len s ret x)
    (b : Direct.UserCopy.Bulk.Buffers SlotModel.HighCert.Writable D wr i k q len s x.ram)
    (span : Direct.UserCopy.Bulk.Span m wr i va len) (lt : j < len.toNat)
    (record : ∀ a v, Direct.UserCopy.Bulk.journal wr x.ram i va q len.toNat a v → J a v)
    (slot : C → i ≠ 0)
    (offK : C → ∀ n, n < len.toNat → ¬ Kernel.Spec.PageTable.privatePage.contains (q + bump n))
    (kfree : ∀ p, K p → ¬ KStack p) (klow : ∀ p, K p → p.toNat < 2^32)
    (keepK : ∀ n, n < len.toNat → ¬ K (q + bump n))
    (hw : valid w) (keyQ : HighCert.OffKey w q len.toNat) :
    HighCert.ATrackTP w C K D J
      (Direct.UserCopy.Bulk.cycleCost m i (va+bump j) (len-bump j)) y
      (Direct.UserCopy.Bulk.Progress wr i va k q len s ret x
        (j+Direct.UserCopy.Bulk.amount va len j)) := by
  have c := span.piece lt b.tree h.frame
  have t := SlotModel.UserCopy.Bulk.Piece.transfer c b (g.buffers h.space b) h.space.low g.frame
    record
  have userP : ∀ n, n < Direct.UserCopy.Bulk.count wr (Direct.UserCopy.Bulk.ptr wr va k j)
      (Direct.UserCopy.Bulk.ptr wr k va j) (len-bump j) →
      (c6iMetalLayout.slotRange i).contains (Direct.UserMap.translatePA m i (va+bump j) + bump n) := by
    intro n hn
    rw [Direct.UserCopy.Bulk.taken] at hn
    have size := c.size
    exact Kernel.Spec.PageTable.userByteAddress_in_slot (HighCopy.chunk_byte c.access (by omega))
  have user : C → ∀ n, n < Direct.UserCopy.Bulk.count wr (Direct.UserCopy.Bulk.ptr wr va k j)
      (Direct.UserCopy.Bulk.ptr wr k va j) (len-bump j) →
      ¬ Kernel.Spec.PageTable.privatePage.contains
        (Direct.UserMap.translatePA m i (va+bump j) + bump n) :=
    fun hc n hn => Direct.UserCopy.Bulk.slot_private (slot hc) (userP n hn)
  have kernAt : ∀ n, n < Direct.UserCopy.Bulk.count wr (Direct.UserCopy.Bulk.ptr wr va k j)
      (Direct.UserCopy.Bulk.ptr wr k va j) (len-bump j) → q + bump j + bump n = q + bump (j+n) ∧
      j + n < len.toNat := by
    intro n hn
    rw [Direct.UserCopy.Bulk.taken] at hn
    have fit := c.fit
    refine ⟨?_,by omega⟩
    rw [BitVec.add_assoc,bump_add]
  have kern : C → ∀ n, n < Direct.UserCopy.Bulk.count wr (Direct.UserCopy.Bulk.ptr wr va k j)
      (Direct.UserCopy.Bulk.ptr wr k va j) (len-bump j) →
      ¬ Kernel.Spec.PageTable.privatePage.contains (q + bump j + bump n) := by
    intro hc n hn
    obtain ⟨eq,lt'⟩ := kernAt n hn
    rw [eq]
    exact offK hc (j+n) lt'
  have offA : C → ∀ n, n < Direct.UserCopy.Bulk.count wr (Direct.UserCopy.Bulk.ptr wr va k j)
      (Direct.UserCopy.Bulk.ptr wr k va j) (len-bump j) →
      ¬ Kernel.Spec.PageTable.privatePage.contains
        (Direct.UserCopy.Bulk.vaOf wr (q+bump j) (Direct.UserMap.translatePA m i (va+bump j)) +
          bump n) := by
    intro hc n hn
    cases wr
    · exact user hc n hn
    · exact kern hc n hn
  have offD : C → ∀ n, n < Direct.UserCopy.Bulk.count wr (Direct.UserCopy.Bulk.ptr wr va k j)
      (Direct.UserCopy.Bulk.ptr wr k va j) (len-bump j) →
      ¬ Kernel.Spec.PageTable.privatePage.contains
        (Direct.UserCopy.Bulk.vaOf wr (Direct.UserMap.translatePA m i (va+bump j)) (q+bump j) +
          bump n) := by
    intro hc n hn
    cases wr
    · exact kern hc n hn
    · exact user hc n hn
  have away : ∀ n, n < Direct.UserCopy.Bulk.count wr (Direct.UserCopy.Bulk.ptr wr va k j)
      (Direct.UserCopy.Bulk.ptr wr k va j) (len-bump j) →
      ¬ K (Direct.UserCopy.Bulk.vaOf wr (Direct.UserMap.translatePA m i (va+bump j)) (q+bump j) +
        bump n) := by
    intro n hn hk
    cases wr
    · obtain ⟨eq,lt'⟩ := kernAt n hn
      change K (q + bump j + bump n) at hk
      rw [eq] at hk
      exact keepK (j+n) lt' hk
    · have up := Direct.UserCopy.Bulk.slot_high (userP n hn)
      have := klow _ hk
      change (Direct.UserMap.translatePA m i (va+bump j) + bump n).toNat < 2^32 at this
      omega
  have keyU : HighCert.OffKey w (Direct.UserMap.translatePA m i (va+bump j))
      (Direct.UserCopy.Bulk.count wr (Direct.UserCopy.Bulk.ptr wr va k j)
        (Direct.UserCopy.Bulk.ptr wr k va j) (len-bump j)) := by
    rw [Direct.UserCopy.Bulk.taken]
    exact (HighCert.safeMapped hw c.access c.size).offKey
  have keyK : HighCert.OffKey w (q + bump j)
      (Direct.UserCopy.Bulk.count wr (Direct.UserCopy.Bulk.ptr wr va k j)
        (Direct.UserCopy.Bulk.ptr wr k va j) (len-bump j)) := by
    rw [Direct.UserCopy.Bulk.taken]
    exact keyQ.sub j _ c.fit
  have keyA : HighCert.OffKey w
      (Direct.UserCopy.Bulk.vaOf wr (q+bump j) (Direct.UserMap.translatePA m i (va+bump j)))
      (Direct.UserCopy.Bulk.count wr (Direct.UserCopy.Bulk.ptr wr va k j)
        (Direct.UserCopy.Bulk.ptr wr k va j) (len-bump j)) := by
    cases wr
    · exact keyU
    · exact keyK
  have keyD : HighCert.OffKey w
      (Direct.UserCopy.Bulk.vaOf wr (Direct.UserMap.translatePA m i (va+bump j)) (q+bump j))
      (Direct.UserCopy.Bulk.count wr (Direct.UserCopy.Bulk.ptr wr va k j)
        (Direct.UserCopy.Bulk.ptr wr k va j) (len-bump j)) := by
    cases wr
    · exact keyK
    · exact keyU
  have run := UserCopy.Bulk.cycleTameP (SlotModel.UserCopy.Bulk.Progress.head g h b)
    (Direct.UserCopy.Bulk.pending lt)
    (congrArg (Direct.UserMap.translatePA m i) (Direct.UserCopy.Bulk.selected wr va k j)) c.high t
    offA offD away kfree keyA keyD
  rw [Direct.UserCopy.Bulk.selected] at run
  exact run.weaken fun _ step => g.next h.space b span c step

theorem UserCopy.Bulk.Progress.doneTameP
    (g : Direct.UserCopy.Bulk.Progress wr i va k q len s ret x len.toNat y)
    (h : SlotModel.UserCopy.Bulk.Request m wr i va len s ret x)
    (b : Direct.UserCopy.Bulk.Buffers SlotModel.HighCert.Writable D wr i k q len s x.ram)
    (kfree : ∀ p, K p → ¬ KStack p) :
    HighCert.ATrackTP w C K D J (2+9) y (Direct.UserCopy.Bulk.Success wr i va q len s ret x) := by
  have eq : len-bump len.toNat = 0 :=
    BitVec.eq_of_toNat_eq ((Direct.UserCopy.Bulk.remaining (Nat.le_refl len.toNat)).trans
      (Nat.sub_self _))
  refine HighCert.ATrackTP.ofStack ((UserCopy.Bulk.test g.pc g.toCursors).bind ?_) kfree
  intro z t
  refine (UserCopy.Bulk.finish h.toCaller (t.pc.trans (ite_eq_left eq)) t.sp t.bp
    (v := 0) (by rw [t.mem,g.code]) (by rw [t.mem]; exact g.words)).weaken ?_
  intro w r
  refine ⟨r.post (by rw [t.mem]; exact g.frame),?_,?_,?_⟩
  all_goals rw [r.mem,t.mem]
  · exact g.bytes
  · exact (g.buffers h.space b).backed
  · exact g.keep

theorem UserCopy.Bulk.loopTameP (hw : valid w) (span : Direct.UserCopy.Bulk.Span m wr i va len)
    (fuel : Nat)
    (le : j ≤ len.toNat) (bound : len.toNat ≤ j+fuel) :
    ∃ n, ∀ {C K D J k q s ret x y}, SlotModel.UserCopy.Bulk.Request m wr i va len s ret x →
      Direct.UserCopy.Bulk.Buffers SlotModel.HighCert.Writable D wr i k q len s x.ram →
      (∀ a v, Direct.UserCopy.Bulk.journal wr x.ram i va q len.toNat a v → J a v) →
      (C → i ≠ 0) →
      (C → ∀ n, n < len.toNat → ¬ Kernel.Spec.PageTable.privatePage.contains (q + bump n)) →
      (∀ p, K p → ¬ KStack p) → (∀ p, K p → p.toNat < 2^32) →
      (∀ n, n < len.toNat → ¬ K (q + bump n)) → HighCert.OffKey w q len.toNat →
      Direct.UserCopy.Bulk.Progress wr i va k q len s ret x j y →
      HighCert.ATrackTP w C K D J n y (Direct.UserCopy.Bulk.Success wr i va q len s ret x) := by
  induction fuel generalizing j with
  | zero =>
    have eq : j = len.toNat := by omega
    subst j
    exact ⟨2+9,fun h b _ _ _ kfree _ _ _ g => UserCopy.Bulk.Progress.doneTameP g h b kfree⟩
  | succ fuel ih =>
    by_cases eq : j = len.toNat
    · subst j
      exact ⟨2+9,fun h b _ _ _ kfree _ _ _ g => UserCopy.Bulk.Progress.doneTameP g h b kfree⟩
    have lt : j < len.toNat := by omega
    obtain ⟨pos,fit⟩ := Direct.UserCopy.Bulk.amount_fit va lt
    obtain ⟨n,tail⟩ := ih fit (by omega)
    refine ⟨Direct.UserCopy.Bulk.cycleCost m i (va+bump j) (len-bump j) + n,?_⟩
    intro C K D J k q s ret x y h b record slot offK kfree klow keepK keyQ g
    exact (UserCopy.Bulk.Progress.runTameP g h b span lt record slot offK kfree klow keepK hw
      keyQ).bind fun _ next => tail h b record slot offK kfree klow keepK keyQ next

theorem UserCopy.Bulk.successTameP (hw : valid w) (ne : len ≠ 0)
    (good : Direct.UserCopy.Access.result m wr i va len = 0) :
    ∃ n, ∀ {C K D J k q s ret x}, SlotModel.UserCopy.Bulk.Request m wr i va len s ret x →
      Direct.UserCopy.Bulk.user (!wr) x = k →
      Direct.UserCopy.Bulk.Buffers SlotModel.HighCert.Writable D wr i k q len s x.ram →
      (∀ a v, Direct.UserCopy.Bulk.journal wr x.ram i va q len.toNat a v → J a v) →
      (C → i ≠ 0) →
      (C → ∀ n, n < len.toNat → ¬ Kernel.Spec.PageTable.privatePage.contains (q + bump n)) →
      (∀ p, K p → ¬ KStack p) → (∀ p, K p → p.toNat < 2^32) →
      (∀ n, n < len.toNat → ¬ K (q + bump n)) → HighCert.OffKey w q len.toNat →
      HighCert.ATrackTP w C K D J n x (Direct.UserCopy.Bulk.Success wr i va q len s ret x) := by
  obtain ⟨fit,allowed,n,pre⟩ := UserCopy.Bulk.accepted ne good
  have span : Direct.UserCopy.Bulk.Span m wr i va len := ⟨fit,allowed⟩
  obtain ⟨t,run⟩ := UserCopy.Bulk.loopTameP hw span len.toNat (Nat.zero_le _) (by omega)
  refine ⟨n+t,?_⟩
  intro C K D J k q s ret x h arg b record slot offK kfree klow keepK keyQ
  refine (HighCert.ATrackTP.ofStack (pre h) kfree).bind ?_
  intro y ready
  exact run h b record slot offK kfree klow keepK keyQ
    (Direct.UserCopy.Bulk.Progress.first ready h.start arg h.size)

end Bulk

section Whole
variable {w : InitialWorld}

theorem UserCopy.Bulk.copyTameP (hw : valid w) (m : Ram) (wr : Bool) (i : Fin 16) (va len : Addr) :
    ∃ n, ∀ {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {q s ret x},
      SlotModel.UserCopy.Bulk.Request m wr i va len s ret x →
      (len ≠ 0 → Direct.UserCopy.Access.result m wr i va len = 0 →
        Direct.UserCopy.Bulk.Buffers SlotModel.HighCert.Writable D wr i
          (Direct.UserCopy.Bulk.user (!wr) x) q len s x.ram) →
      (len ≠ 0 → Direct.UserCopy.Access.result m wr i va len = 0 →
        ∀ a v, Direct.UserCopy.Bulk.journal wr x.ram i va q len.toNat a v → J a v) →
      (C → i ≠ 0) →
      (C → ∀ n, n < len.toNat → ¬ Kernel.Spec.PageTable.privatePage.contains (q + bump n)) →
      (∀ p, K p → ¬ KStack p) → (∀ p, K p → p.toNat < 2^32) →
      (∀ n, n < len.toNat → ¬ K (q + bump n)) →
      (len ≠ 0 → Direct.UserCopy.Access.result m wr i va len = 0 → HighCert.OffKey w q len.toNat) →
      HighCert.ATrackTP w C K D J n x (Direct.UserCopy.Bulk.Result wr i va q len s ret x) := by
  by_cases ne : len = 0
  · refine ⟨32,?_⟩
    intro C K D J q s ret x h _ _ _ _ kfree _ _ _
    exact HighCert.ATrackTP.ofStack ((UserCopy.Bulk.empty ne h).weaken fun _ p =>
      Direct.UserCopy.Bulk.Post.noCopy p
        (by rw [Direct.UserCopy.Access.result,ite_eq_left ne]) (.inl ne)) kfree
  by_cases good : Direct.UserCopy.Access.result m wr i va len = 0
  · obtain ⟨n,run⟩ := UserCopy.Bulk.successTameP hw ne good
    refine ⟨n,?_⟩
    intro C K D J q s ret x h b log slot offK kfree klow keepK keyQ
    have eq := (Direct.UserCopy.Access.result_frame h.frame wr va len).trans good
    exact (run h rfl (b ne good) (log ne good) slot offK kfree klow keepK (keyQ ne good)).weaken fun _ p =>
      Direct.UserCopy.Bulk.Success.complete p eq ne
  obtain ⟨n,run⟩ := UserCopy.Bulk.rejected good
  refine ⟨n,?_⟩
  intro C K D J q s ret x h _ _ _ _ kfree _ _ _
  have eq := (Direct.UserCopy.Access.result_frame h.frame wr va len).trans
    ((Direct.UserCopy.Access.result_cases m wr i va len).resolve_left good)
  exact HighCert.ATrackTP.ofStack ((run h).weaken fun _ p =>
    Direct.UserCopy.Bulk.Post.noCopy p eq (.inr (by decide))) kfree

end Whole
end Kernel.Proofs.Direct.SlotModel.StackCopy
