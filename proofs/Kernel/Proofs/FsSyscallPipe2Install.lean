import Kernel.Proofs.FsSyscallPipe2CreateCall
import Kernel.Proofs.FsSyscallPipe2Scans

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll ReleaseP)
open Kernel.Proofs.KernelObjects.FdPipe.PipeCreate (freeCount firstPipe)
open Kernel.Proofs.Direct.FsRun.Create (refs used)
open Kernel.Proofs.Direct.FsRun.Count (emfile)
open Kernel.Proofs.Direct.SlotModel.SysSeek.Body (avoid_high)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
local notation "lm" => Direct.FsRun.lm

variable {U : Fin 4 → Prop}

structure SameCall (x0 x : View) : Prop where
  ram : x.ram = x0.ram
  bx : x.regs[3] = x0.regs[3]
  bp : x.regs[5] = x0.regs[5]
  r14 : x.regs[14] = x0.regs[14]
  r15 : x.regs[15] = x0.regs[15]
  pc : x.pc = 0x2023c0
  sp : x.regs[4] = 0x123fec8
  ret : memLoad x.ram 0x123fec8 64 = 0x202d8e
  rd : x.regs[7] = 0x123fee0
  wr : x.regs[6] = 0x123fee4

theorem SameCall.saved_eq {x0 x : View} (h : SameCall x0 x) :
    Direct.FsRun.Create.saved 0x123fea8 x = Direct.FsRun.Create.saved 0x123fea8 x0 := by
  unfold Direct.FsRun.Create.saved
  rw [h.ram,h.bx,h.bp,h.r14,h.r15]

theorem createU (x0 : View)
    (out : ∀ q, firstPipe x0.ram 0 16 = some q → ∀ r : Fin 4, r.val = q → ¬ U r) :
    ∃ n, ∀ x, SameCall x0 x →
      Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) n x (CreateDone x) := by
  have sstack : Inside Workspace 0x123fea8 40 :=
    ⟨by decide,by decide,fun b l u => .inr (.inl ⟨by simp only [BitVec.reduceToNat] at l; omega,
      by simp only [BitVec.reduceToNat] at u; omega⟩)⟩
  have top {x : View} (h : SameCall x0 x) : Inside Inputs x.regs[4] 8 := by
    rw [h.sp]
    exact ⟨by decide,by decide,fun b l u => Workspace.input (.inr (.inl
      ⟨by simp only [BitVec.reduceToNat] at l; omega,by simp only [BitVec.reduceToNat] at u; omega⟩))⟩
  by_cases full : freeCount x0.ram 128 < 2
  · refine ⟨519,fun x h => ?_⟩
    have full' : freeCount x.ram 128 < 2 := by rw [h.ram]; exact full
    refine (FsRecovery.Close.ReleaseP.ofJournal (U := U)
      (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRun.Count.exhausted (ret := 0x202d8e) h.pc full' (top h)
        (by rw [h.sp]; exact h.ret) (by decide))).weaken fun w hw => ?_
    have k (r : Nat) (hr : r < 32) (n0 : r ≠ 0) (n1 : r ≠ 1) (n4 : r ≠ 4) :
        w.regs[r] = x.regs[r] := hw.rest r hr (by simp [n0,n1,n4])
    refine ⟨hw.pc,by rw [hw.sp,h.sp]; decide,k 3 (by decide) (by decide) (by decide) (by decide),
      k 5 (by decide) (by decide) (by decide) (by decide),
      k 12 (by decide) (by decide) (by decide) (by decide),
      k 13 (by decide) (by decide) (by decide) (by decide),
      k 14 (by decide) (by decide) (by decide) (by decide),
      k 15 (by decide) (by decide) (by decide) (by decide),.inl ⟨hw.ax,?_⟩⟩
    rw [hw.ram]
    exact Frame.refl _
  have fp : firstPipe (Direct.FsRun.Create.saved 0x123fea8 x0) 0 16 = firstPipe x0.ram 0 16 :=
    firstPipe_congr fun k _ hk => used_saved (by omega)
  have cnt : freeCount (Direct.FsRun.Create.saved 0x123fea8 x0) 128 = freeCount x0.ram 128 :=
    count_eq fun i hi => (refs_ofile _ i).symm.trans ((refs_saved hi).trans (refs_ofile x0.ram i))
  cases hp : firstPipe x0.ram 0 16 with
  | none =>
    refine ⟨(518 + 10) + (112 + 5),fun x h => ?_⟩
    have full' : ¬ freeCount x.ram 128 < 2 := by rw [h.ram]; exact full
    have sx : Direct.FsRun.Create.saved 0x123fea8 x = Direct.FsRun.Create.saved 0x123fea8 x0 :=
      h.saved_eq
    have pc := h.pc
    have sp := h.sp
    have ret := h.ret
    refine (enteredA (U := U) pc sp full').bind fun z hz => ?_
    obtain ⟨y,e,yram,ky,yax⟩ := hz
    have zram : z.ram = Direct.FsRun.Create.saved 0x123fea8 x := by rw [e.ram,saved_eq yram ky]
    have busy : ∀ i, i < 16 → used z.ram i ≠ 0 := fun i hi =>
      firstPipe_none (by rw [zram,sx,fp]; exact hp) i (Nat.zero_le _) hi
    refine (FsRecovery.Close.ReleaseP.ofJournal (U := U)
      (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRun.Create.no_pipe e.pc e.index
        busy)).bind fun a ha => ?_
    obtain ⟨pa,ka,ma⟩ := ha
    have spa : a.regs[4] = 0x123fea8 := (ka 4 (by decide) (by decide)).trans e.sp
    have target : memLoad y.ram (0x123fea8+32) 64 = 0x202d8e := by rw [yram]; exact ret
    have words : Direct.FsRun.Create.Words 0x123fea8 0x202d8e y a.ram := by
      rw [ma,e.ram]
      exact Direct.FsRun.Create.saved_words dstack target
    refine (FsRecovery.Close.ReleaseP.ofJournal (U := U)
      (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRun.Create.restore pa spa sstack
        (by decide) words)).weaken fun w r => ?_
    have mid (j : Nat) (hj : j < 32) (n0 : j ≠ 0) (n1 : j ≠ 1) (n3 : j ≠ 3) (n4 : j ≠ 4)
        (n5 : j ≠ 5) (n14 : j ≠ 14) (n15 : j ≠ 15) (n2 : j ≠ 2) (n8 : j ≠ 8) (n9 : j ≠ 9)
        (n10 : j ≠ 10) (n11 : j ≠ 11) : w.regs[j] = x.regs[j] :=
      (r.rest j hj (by simp [n3,n4,n5,n14,n15])).trans ((ka j hj (by simp [n9,n10,n11])).trans
        ((e.rest j hj (by simp [n1,n2,n4,n5,n8,n9])).trans (ky j hj (by simp [n0,n1]))))
    refine ⟨r.pc,by rw [r.sp]; decide,
      r.bx.trans (ky 3 (by decide) (by decide)),r.bp.trans (ky 5 (by decide) (by decide)),
      mid 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      mid 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      r.r14.trans (ky 14 (by decide) (by decide)),r.r15.trans (ky 15 (by decide) (by decide)),
      .inl ⟨?_,?_⟩⟩
    · exact (r.rest 0 (by decide) (by decide)).trans ((ka 0 (by decide) (by decide)).trans
        ((e.rest 0 (by decide) (by decide)).trans yax))
    · rw [r.ram,ma,zram]
      exact frame_saved x
  | some q =>
    obtain ⟨_,hq16,qfree,qbusy⟩ := firstPipe_some (m := Direct.FsRun.Create.saved 0x123fea8 x0)
      (by rw [fp]; exact hp)
    obtain ⟨j1,j2,rows,z1,b1,z2,b2⟩ := rows2 (m := Direct.FsRun.Create.saved 0x123fea8 x0) (q := q)
      (by omega) (by rw [cnt]; omega)
    refine ⟨(518 + 10) + allocCost q j1 j2,fun x h => ?_⟩
    have full' : ¬ freeCount x.ram 128 < 2 := by rw [h.ram]; exact full
    have sx : Direct.FsRun.Create.saved 0x123fea8 x = Direct.FsRun.Create.saved 0x123fea8 x0 :=
      h.saved_eq
    have pc := h.pc
    have sp := h.sp
    have ret := h.ret
    have rd := h.rd
    have wr := h.wr
    refine (enteredA (U := U) pc sp full').bind fun z hz => ?_
    obtain ⟨y,e,yram,ky,yax⟩ := hz
    have zram : z.ram = Direct.FsRun.Create.saved 0x123fea8 x := by rw [e.ram,saved_eq yram ky]
    have rdz : z.regs[7] = 0x123fee0 :=
      (e.rest 7 (by decide) (by decide)).trans ((ky 7 (by decide) (by decide)).trans rd)
    have wrz : z.regs[6] = 0x123fee4 :=
      (e.rest 6 (by decide) (by decide)).trans ((ky 6 (by decide) (by decide)).trans wr)
    have target : memLoad y.ram (0x123fea8+32) 64 = 0x202d8e := by rw [yram]; exact ret
    have zram' : z.ram = Direct.FsRun.Create.saved 0x123fea8 x0 := zram.trans sx
    refine (allocWith e rdz wrz target (by omega) (by rw [zram']; exact qfree)
      (fun i hi => by rw [zram']; exact qbusy i (Nat.zero_le _) hi) (by rw [zram']; exact rows)
      (by rw [zram']; exact z1) (by rw [zram']; exact b1) (by rw [zram']; exact z2)
      (by rw [zram']; exact b2) (out q hp)).weaken fun w hw => ?_
    obtain ⟨v,r,ax,vram,r12,r13⟩ := hw
    have zx (j : Nat) (hj : j < 32) (n0 : j ≠ 0) (n1 : j ≠ 1) (n2 : j ≠ 2) (n4 : j ≠ 4)
        (n5 : j ≠ 5) (n8 : j ≠ 8) (n9 : j ≠ 9) : z.regs[j] = x.regs[j] :=
      (e.rest j hj (by simp [n1,n2,n4,n5,n8,n9])).trans (ky j hj (by simp [n0,n1]))
    refine ⟨r.pc,by rw [r.sp]; decide,
      r.bx.trans (ky 3 (by decide) (by decide)),r.bp.trans (ky 5 (by decide) (by decide)),
      (r.rest 12 (by decide) (by decide)).trans (r12.trans (zx 12 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))),
      (r.rest 13 (by decide) (by decide)).trans (r13.trans (zx 13 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))),
      r.r14.trans (ky 14 (by decide) (by decide)),r.r15.trans (ky 15 (by decide) (by decide)),
      .inr ⟨q,j1,j2,by rw [h.ram]; exact hp,
        rows.congr fun i hi => by rw [← sx]; exact (refs_saved hi).symm,
        (r.rest 0 (by decide) (by decide)).trans ax,by rw [r.ram,vram,zram]⟩⟩

theorem test_jne (af : Bool) (v : Addr) : condHolds 5#4 (testSpec af v v) = !(v == 0) := by
  change (!(v &&& v == 0)) = _
  rw [BitVec.and_self]

theorem call_frame (m : Ram) :
    Frame (fun p => ¬ Window 0x123fea8 40 p) m (memStore m 0x123fec8 (0x202d8e : Addr)) :=
  Direct.BootPT.store_frame _ _ _ ⟨by decide,fun p hp => by
    unfold Window at hp; simp only [BitVec.reduceToNat]; omega⟩

theorem call_pipes (m : Ram) :
    firstPipe (memStore m 0x123fec8 (0x202d8e : Addr)) 0 16 = firstPipe m 0 16 :=
  firstPipe_congr fun k _ hk => by
    have a := Direct.FsRun.pipe_nat (p := k) (by omega)
    exact (call_frame m).load ⟨by omega,by omega,fun p lo hi w => by unfold Window at w; omega⟩

theorem prepCall {u : View} (pc : u.pc = 0x202d7e) (sp : u.regs[4] = 0x123fed0)
    (bp : u.regs[5] = 0x123ff10) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) 4 u (fun x => x.pc = 0x2023c0 ∧
      x.regs[4] = 0x123fec8 ∧ x.regs[7] = 0x123fee0 ∧ x.regs[6] = 0x123fee4 ∧
      x.regs[13] = u.regs[0] ∧ KeepsRegs [4,6,7,13] u.regs x.regs ∧
      x.ram = memStore u.ram 0x123fec8 (0x202d8e : Addr)) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202d7e rfl unchanged) with [Form.move]
  slot_avoid_step (mark _ _ ip202d81 rfl unchanged) with [Form.lea,bp]
  slot_avoid_step (mark _ _ ip202d85 rfl unchanged) with [Form.lea,bp]
  refine AvoidCert.call (mark _ _ ip202d89 rfl unchanged) 0x2023c0 0x202d8e
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · try simp only [sp]
    slot_guard [sp]
  · try simp only [sp]
    exact Avoids.sub (avoid_high (by decide) (by decide) (by decide))
      fun _ hp => FsRecovery.Close.ReleaseAll.of hp
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · simp [sp]
  · simp
  · simp
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2.1,Ne.symm keep.2.2.2]
  · simp [sp]

theorem resultA {w : View} (pc : w.pc = 0x202d8e) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) 2 w (fun v =>
      v.pc = (if w.regs[0] = 0 then 0x202d97 else 0x202d09) ∧ v.regs = w.regs ∧
      v.ram = w.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202d8e rfl unchanged) with [Form.test64]
  refine AvoidCert.jcc32 (mark _ _ ip202d91 rfl unchanged) 0x202d09 0x202d97
    (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨?_,rfl,rfl⟩
  rw [test_jne]
  by_cases h : w.regs[0] = 0 <;> simp [h]

structure CallDone (u w : View) : Prop where
  sp : w.regs[4] = 0x123fed0
  bx : w.regs[3] = u.regs[3]
  bp : w.regs[5] = u.regs[5]
  r12 : w.regs[12] = u.regs[12]
  r13 : w.regs[13] = u.regs[0]
  r14 : w.regs[14] = u.regs[14]
  r15 : w.regs[15] = u.regs[15]
  result : (w.pc = 0x202d09 ∧ w.regs[0] = emfile ∧
      Frame (fun p => ¬ Window 0x123fea8 40 p) u.ram w.ram) ∨
    (w.pc = 0x202d97 ∧ w.regs[0] = 0 ∧ ∃ q j1 j2 m0, firstPipe u.ram 0 16 = some q ∧
      Rows2 u.ram j1 j2 ∧ Frame (fun p => ¬ Window 0x123fea8 40 p) u.ram m0 ∧
      w.ram = allocRam m0 q j1 j2)

theorem wide_frame {m m' : Ram} (fr : Frame (fun p => ¬ Window 0x123fea8 32 p) m m') :
    Frame (fun p => ¬ Window 0x123fea8 40 p) m m' :=
  fr.mono fun p hp w => hp (by unfold Window at w ⊢; omega)

theorem callA {u : View} (pc : u.pc = 0x202d7e) (sp : u.regs[4] = 0x123fed0)
    (bp : u.regs[5] = 0x123ff10)
    (out : ∀ q, firstPipe u.ram 0 16 = some q → ∀ r : Fin 4, r.val = q → ¬ U r) :
    ∃ n, Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) n u (CallDone u) := by
  let x0 : View := ⟨0x2023c0,u.regs,u.flags,memStore u.ram 0x123fec8 (0x202d8e : Addr)⟩
  obtain ⟨n,run⟩ := createU (U := U) x0 (fun q hq => out q (by rw [← call_pipes]; exact hq))
  refine ⟨4 + (n + 2),(prepCall pc sp bp).bind fun x hx => ?_⟩
  obtain ⟨px,spx,rdx,wrx,r13x,kx,mx⟩ := hx
  have same : SameCall x0 x := ⟨mx,kx 3 (by decide) (by decide),kx 5 (by decide) (by decide),
    kx 14 (by decide) (by decide),kx 15 (by decide) (by decide),px,spx,
    by rw [mx]; exact word64_at _ _ _,rdx,wrx⟩
  refine (run x same).bind fun w hw => ?_
  refine (resultA hw.pc).weaken fun v hv => ?_
  obtain ⟨pv,rv,mv⟩ := hv
  refine ⟨by rw [rv]; exact hw.sp,by rw [rv]; exact hw.bx.trans (kx 3 (by decide) (by decide)),
    by rw [rv]; exact hw.bp.trans (kx 5 (by decide) (by decide)),
    by rw [rv]; exact hw.r12.trans (kx 12 (by decide) (by decide)),
    by rw [rv]; exact hw.r13.trans r13x,
    by rw [rv]; exact hw.r14.trans (kx 14 (by decide) (by decide)),
    by rw [rv]; exact hw.r15.trans (kx 15 (by decide) (by decide)),?_⟩
  rcases hw.result with ⟨ax,fr⟩ | ⟨q,j1,j2,hq,rows,ax,ram⟩
  · have ne : w.regs[0] ≠ 0 := by rw [ax]; decide
    refine .inl ⟨by rw [pv,ite_eq_right ne],by rw [rv]; exact ax,?_⟩
    rw [mv]
    exact (call_frame u.ram).trans (wide_frame (by rw [← mx]; exact fr))
  · refine .inr ⟨by rw [pv,ite_eq_left ax],by rw [rv]; exact ax,q,j1,j2,
      Direct.FsRun.Create.saved 0x123fea8 x,by rw [← call_pipes,← mx]; exact hq,
      rows.congr fun i hi => by rw [mx]; exact (refs_stack hi (by decide) (by decide)).symm,
      (call_frame u.ram).trans (wide_frame (by rw [← mx]; exact frame_saved x)),
      by rw [mv]; exact ram⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
