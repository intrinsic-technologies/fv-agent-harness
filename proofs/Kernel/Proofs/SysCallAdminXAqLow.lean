import Kernel.Proofs.RunServiceSlotIdle
import Kernel.Proofs.SysCallAdminXAq
import Kernel.Proofs.SysCallAdminAqSites

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NicAdmin.Submit (entryAdd entryOpcode header)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {x : View} {h : Nat}
  {a : Addr} {op : BitVec 8}

def LowKeep (p : Addr) : Prop := p.toNat < 0x62aa00

abbrev AqTrackX (w : InitialWorld) (h : Nat) :=
  HighCert.DTrackL w DmaRun.InputByte (AqLog h) LowKeep

def KeptOff (d : Write) : Prop := ∀ q byte, (q,byte) ∈ d.journal → ¬ LowKeep q

omit [Kernel.Proofs.NetworkConfig] in
theorem aqKept {n : Nat} (g : Inside (AqByte h) a (n/8)) (v : BitVec n) : KeptOff (.store a v) := by
  intro q byte hit k
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a q v byte).mp hit
  have hq := g.byte j hj
  have := aqSlot_nat h
  have := Nat.mod_lt h (show 32 > 0 by decide)
  unfold AqByte Window at hq
  unfold LowKeep at k
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem keptNmi {p : Addr} (k : LowKeep p) :
    ¬ NmiFrameBytes awsInterruptProfile p := by
  intro nmi
  rw [InterruptFrame.inside] at nmi
  unfold LowKeep at k
  omega

theorem aqPause {i : Nat} {s z : PlatformState} {ob : StepObs}
    (p : HighCert.KernelPauseStep w e sig i s z ob) :
    HighCert.StoresAvoid LowKeep e sig i s :=
  fun q v mem hq => keptNmi hq (ProcessRun.Family.pauseStores p q v mem)

macro "xtrack_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine HighCert.DTrackL.issue $site ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [Direct.Form.read8,Direct.Form.imm32,Direct.Form.nop,
     Direct.Form.load32,Direct.Form.compare8,Direct.Form.jcc,shortReg,$facts,*]))

omit [Kernel.Proofs.NetworkConfig] in
theorem tailX {y : View} {i : Nat} (pc : y.pc = 0x209de6) (idx : y.regs[1] = bump i) (hi : i < 16) :
    AqTrackX w h 3 y (Kernel.Proofs.Direct.FlowCert.CountedTail 1 (i+1) 16 0x209de0 0x209def y) := by
  apply HighCert.DTrackL.atPc pc
  refine HighCert.DTrackL.issue FlowCert.ip209de6 rfl ?_ (fun _ => ?_)
  all_goals try direct_regs [idx,bump_next]
  refine HighCert.DTrackL.issue FlowCert.ip209de9 rfl ?_ (fun _ => ?_)
  all_goals try direct_normalize
  refine HighCert.DTrackL.jcc FlowCert.ip209ded 0x209de0 0x209def (by decide +kernel) (by decide)
    (by decide) rfl ?_
  all_goals try direct_normalize
  apply HighCert.DTrackL.done
  refine ⟨bump_branch (limit := 16) (i+1) hi (by decide) _ _,?_,?_,rfl,rfl⟩
  · intro j hj keep
    have ne : 1 ≠ j := fun eq => keep (by simp [eq])
    simp [ne]
  · simp

omit [Kernel.Proofs.NetworkConfig] in
theorem putIdT (pc : x.pc = 0x209db9) (hh : h < 13)
    (offset : x.regs[0] = bump (h*64)) (tag : x.regs[13] = bump h) :
    AqTrackX w h 1 x (fun y => y.pc = 0x209dc1 ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram (Tx.adminSqEntryAddr h) (BitVec.ofNat 16 h)) := by
  refine HighCert.DTrackL.dma NicAdmin.Submit.dma209db9 pc ?_ ?_ ?_ fun _ => ?_
  · change Inside Direct.FlowCert.Dma (x.regs[0] + 0x1601000#64) 2
    rw [offset,entryAdd hh]
    simpa using (FlowCert.adminInside h).sub 0 2 (by decide)
  · intro sample
    change HighCert.Journal (AqLog h) (.store (x.regs[0] + 0x1601000#64) (x.regs[13].setWidth 16))
    rw [offset,entryAdd hh]
    exact aqLogged (by simpa using (aqInside h).sub 0 2 (by decide)) _
  · intro sample
    change KeptOff (.store (x.regs[0] + 0x1601000#64) (x.regs[13].setWidth 16))
    rw [offset,entryAdd hh]
    exact aqKept (by simpa using (aqInside h).sub 0 2 (by decide)) _
  · apply HighCert.DTrackL.done
    refine ⟨?_,rfl,?_⟩
    · change x.pc + 8 = 0x209dc1
      rw [pc]; rfl
    · change memStore x.ram (x.regs[0] + 0x1601000#64) (x.regs[13].setWidth 16) = _
      rw [offset,entryAdd hh,tag,bump,BitVec.setWidth_ofNat_of_le (by decide)]

omit [Kernel.Proofs.NetworkConfig] in
theorem putOpcodeT (pc : x.pc = 0x209dc1) (hh : h < 13)
    (offset : x.regs[0] = bump (h*64)) (di : x.regs[7] = 0x123fe90)
    (byte : memLoad x.ram (0x123fe90+2) 8 = op) :
    AqTrackX w h 2 x (fun y => y.pc = 0x209dcb ∧ KeepsRegs [1] x.regs y.regs ∧
      y.ram = memStore x.ram (Tx.adminSqEntryAddr h + 2) op) := by
  apply HighCert.DTrackL.atPc pc
  xtrack_step ip209dc1 with [Form.read8,di]
  · exact (cmdWs.sub 2 1 (by decide)).mono fun _ hp => .inl hp
  refine HighCert.DTrackL.dma NicAdmin.Submit.dma209dc5 rfl ?_ ?_ ?_ fun _ => ?_
  · direct_regs [Direct.NicAdmin.Submit.dma8,Direct.Form.store8,offset,entryOpcode hh]
    exact (FlowCert.adminInside h).sub 2 1 (by decide)
  · intro sample
    direct_regs [Direct.NicAdmin.Submit.dma8,Direct.Form.store8,offset,entryOpcode hh]
    exact aqLogged ((aqInside h).sub 2 1 (by decide)) _
  · intro sample
    show KeptOff _
    direct_regs [Direct.NicAdmin.Submit.dma8,Direct.Form.store8,offset,entryOpcode hh]
    exact aqKept ((aqInside h).sub 2 1 (by decide)) _
  · direct_regs [Direct.NicAdmin.Submit.dma8,Direct.Form.store8,offset,entryOpcode hh]
    refine HighCert.DTrackL.done ⟨rfl,?_,?_⟩
    · intro j hj keep
      simp at keep
      simp [Ne.symm keep]
    · simpa using congrArg (memStore x.ram (Tx.adminSqEntryAddr h + 2)) byte

omit [Kernel.Proofs.NetworkConfig] in
theorem loopStepT {i : Nat} {y : View} (ax : x.regs[0] = Tx.adminSqEntryAddr h)
    (di : x.regs[7] = 0x123fe90) (hi : i < 16) (hl : FlowCert.AdminLoop x 0x123fe90 h i y) :
    AqTrackX w h 5 y (FlowCert.AdminLoop x 0x123fe90 h (i+1)) := by
  have pc : y.pc = 0x209de0 := hl.pc.trans (by simp [Nat.ne_of_lt hi])
  have dst := (hl.regs 0 (by decide) (by decide)).trans ax
  have arg := (hl.regs 7 (by decide) (by decide)).trans di
  have read : Inside Direct.Workspace (FlowCert.dword 0x123fe90 i) 4 := cmdWs.sub _ _ (by omega)
  have write : Inside FlowCert.Dma (FlowCert.dword (Tx.adminSqEntryAddr h) i) 4 :=
    (FlowCert.adminInside h).sub _ _ (by omega)
  have logw : Inside (AqByte h) (FlowCert.dword (Tx.adminSqEntryAddr h) i) (32/8) :=
    (aqInside h).sub _ _ (by omega)
  have val : memLoad y.ram (FlowCert.dword 0x123fe90 i) 32 = FlowCert.command x.ram 0x123fe90 i :=
    (hl.mem.source (FlowCert.adminInside h)).load read
  apply HighCert.DTrackL.atPc pc
  refine HighCert.DTrackL.issue ip209de0 rfl ?_ fun _ => ?_
  · simp [Direct.Form.load32,View.ea,View.reg,Disp.value,arg,hl.index,FlowCert.scaled4]
    exact read.mono fun _ hp => .inl hp
  direct_normalize
  refine HighCert.DTrackL.dma FlowCert.dma209de3 rfl ?_ ?_ ?_ fun _ => ?_
  · simp [FlowCert.dma32,View.ea,View.reg,Disp.value,dst,hl.index,FlowCert.scaled4]
    exact write
  · intro sample
    show HighCert.Journal (AqLog h) _
    direct_regs [FlowCert.dma32,Direct.Form.store32,gprIndex,dst,hl.index,FlowCert.scaled4]
    exact aqLogged logw _
  · intro sample
    show KeptOff _
    direct_regs [FlowCert.dma32,Direct.Form.store32,gprIndex,dst,hl.index,FlowCert.scaled4]
    exact aqKept logw _
  simp only [FlowCert.dma32]
  direct_normalize
  unfold FlowCert.dword at val
  simp only [dst,arg,hl.index,FlowCert.scaled4,val]
  refine HighCert.DTrackL.weaken ((tailX rfl (by simp [hl.index]) hi)) ?_
  intro z t
  obtain ⟨f,hf⟩ := hl.flags
  refine ⟨t.pc,t.index,?_,?_,?_⟩
  · intro j hj free
    have n2 : 2 ≠ j := fun e => free (by simp [e])
    rw [t.keep j hj (by simp at free; simp [free.1])]
    simp [n2]
    exact hl.regs j hj free
  · rw [t.flags]
    change ∃ f, (cmpSpec (bump (i+1)) (bump 16)).store y.flags = StatusFlags.store f x.flags
    rw [hf,Form.overwrite]
    exact ⟨_,rfl⟩
  · rw [t.ram]
    exact hl.mem.store hi (FlowCert.adminInside h)

omit [Kernel.Proofs.NetworkConfig] in
theorem pointT (pc : x.pc = 0x209dcb) (hh : h < 13) (offset : x.regs[0] = bump (h*64)) :
    AqTrackX w h 3 x (fun y => y.pc = 0x209de0 ∧ y.regs[0] = Tx.adminSqEntryAddr h ∧
      y.regs[1] = 1 ∧ KeepsRegs [0,1] x.regs y.regs ∧ y.ram = x.ram) := by
  apply HighCert.DTrackL.atPc pc
  xtrack_step NicAdmin.Submit.ip209dcb with [Direct.NicAdmin.Submit.aqAddress,offset]
  xtrack_step ip209dd1 with []
  xtrack_step ip209dd6 with []
  refine HighCert.DTrackL.done ⟨rfl,?_,by simp,?_,rfl⟩
  · simpa using Direct.NicAdmin.Submit.entryOr hh
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

omit [Kernel.Proofs.NetworkConfig] in
theorem copyT (pc : x.pc = 0x209de0) (ax : x.regs[0] = Tx.adminSqEntryAddr h)
    (cx : x.regs[1] = 1) (di : x.regs[7] = 0x123fe90) :
    AqTrackX w h (5*15) x (FlowCert.AdminLoop x 0x123fe90 h 16) :=
  HighCert.DTrackL.iterate (FlowCert.AdminLoop x 0x123fe90 h)
    (fun lt hl => loopStepT ax di lt hl) 15 (i := 1) rfl
    ⟨pc,cx,KeepsRegs.refl _ _,
      ⟨StatusFlags.ofRFLAGS x.flags,(StatusFlags.store_ofRFLAGS _).symm⟩,.start⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ownerOffsetT {flag : BitVec 8} (pc : x.pc = 0x209def) (hh : h < 13)
    (tag : x.regs[13] = bump h) (di : x.regs[7] = 0x123fe90)
    (byte : memLoad x.ram (0x123fe90+3) 8 = flag) :
    AqTrackX w h 3 x (fun y => y.pc = 0x209df9 ∧ y.regs[0].setWidth 8 = flag ∧
      y.regs[1] = bump (h*64) ∧ KeepsRegs [0,1] x.regs y.regs ∧ y.ram = x.ram) := by
  apply HighCert.DTrackL.atPc pc
  xtrack_step ip209def with [Direct.Form.read8,di]
  · exact (cmdWs.sub 3 1 (by decide)).mono fun _ hp => .inl hp
  xtrack_step ip209df3 with [Form.move32X,tag]
  xtrack_step ip209df6 with [PrepPci.shl32]
  refine HighCert.DTrackL.done ⟨rfl,?_,?_,?_,rfl⟩
  · simpa using byte
  · simp only [Vector.getElem_set_self]
    exact Direct.NicAdmin.Submit.shifted hh _ _ _
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

omit [Kernel.Proofs.NetworkConfig] in
theorem ownerStoreT {flag : BitVec 8} (pc : x.pc = 0x209df9) (hh : h < 13)
    (si : x.regs[6] = 0x1601000) (cx : x.regs[1] = bump (h*64))
    (al : x.regs[0].setWidth 8 = flag) :
    AqTrackX w h 1 x (fun y => y.pc = 0x209dfd ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram (Tx.adminSqEntryAddr h + 3) flag) := by
  have addr := Direct.NicAdmin.Submit.ownerAddress hh si cx
  refine HighCert.DTrackL.dma NicAdmin.Submit.dma209df9 pc ?_ ?_ ?_ fun _ => ?_
  · change Inside FlowCert.Dma (x.ea (.sib 6 (some 1) 0 (.d8 3)) 4) 1
    rw [addr]
    exact (FlowCert.adminInside h).sub 3 1 (by decide)
  · intro sample
    change HighCert.Journal (AqLog h) (.store (x.ea (.sib 6 (some 1) 0 (.d8 3)) 4)
      (x.regs[0].setWidth 8))
    rw [addr]
    exact aqLogged ((aqInside h).sub 3 1 (by decide)) _
  · intro sample
    change KeptOff (.store (x.ea (.sib 6 (some 1) 0 (.d8 3)) 4) (x.regs[0].setWidth 8))
    rw [addr]
    exact aqKept ((aqInside h).sub 3 1 (by decide)) _
  · apply HighCert.DTrackL.done
    refine ⟨?_,rfl,?_⟩
    · change x.pc + 4 = 0x209dfd
      rw [pc]; rfl
    · change memStore x.ram (x.ea (.sib 6 (some 1) 0 (.d8 3)) 4) (x.regs[0].setWidth 8) = _
      rw [addr,al]

omit [Kernel.Proofs.NetworkConfig] in
theorem aqWriteT {op flag : BitVec 8} (pc : x.pc = 0x209db9) (hh : h < 13)
    (offset : x.regs[0] = bump (h*64)) (tag : x.regs[13] = bump h)
    (si : x.regs[6] = 0x1601000) (di : x.regs[7] = 0x123fe90)
    (byte2 : memLoad x.ram (0x123fe90+2) 8 = op) (byte3 : memLoad x.ram (0x123fe90+3) 8 = flag) :
    AqTrackX w h 85 x (AqPosted h op flag x) := by
  refine (putIdT pc hh offset tag).bind (k := 84) fun y ⟨yp,yr,ym⟩ => ?_
  have rd2 : memLoad y.ram (0x123fe90+2) 8 = op := by
    rw [ym,read_past _ _ _ _ _ (slotApart h hh 2 (by decide)).1]
    exact byte2
  refine (putOpcodeT yp hh (by rw [yr,offset]) (by rw [yr,di]) rd2).bind (k := 82)
    fun z ⟨zp,zr,zm⟩ => ?_
  rw [yr] at zr
  refine (pointT zp hh ((zr 0 (by decide) (by decide)).trans offset)).bind (k := 79)
    fun t ⟨tp,ax,cx,tr,tm⟩ => ?_
  have tdi : t.regs[7] = 0x123fe90 := by
    rw [tr 7 (by decide) (by decide),zr 7 (by decide) (by decide),di]
  have thead : t.ram = header x.ram h op := by rw [tm,zm,ym]; rfl
  refine (copyT tp ax cx tdi).bind (k := 4) fun u hu => ?_
  have upc : u.pc = 0x209def := by simpa using hu.pc
  have ukeep : KeepsRegs [0,1,2] x.regs u.regs :=
    (zr.mono (by simp)).trans ((tr.mono (by simp)).trans (hu.regs.mono (by simp)))
  have rd3 : memLoad u.ram (0x123fe90+3) 8 = flag := by
    have ws : Inside Direct.Workspace (0x123fe90+3) (8/8) := cmdWs.sub 3 1 (by decide)
    rw [(hu.mem.source (FlowCert.adminInside h)).load ws,thead]
    unfold header
    rw [read_past _ _ _ _ _ (slotApart h hh 3 (by decide)).2,
      read_past _ _ _ _ _ (slotApart h hh 3 (by decide)).1]
    exact byte3
  refine (ownerOffsetT upc hh (by rw [ukeep 13 (by decide) (by decide),tag])
    (by rw [ukeep 7 (by decide) (by decide),di]) rd3).bind (k := 1) fun v ⟨vp,al,vcx,vr,vm⟩ => ?_
  refine (ownerStoreT vp hh
    (by rw [vr 6 (by decide) (by decide),ukeep 6 (by decide) (by decide),si]) vcx al).weaken
    fun z' ⟨p,r,m⟩ => ⟨p,?_,⟨u.ram,?_,by rw [m,vm]⟩⟩
  · rw [r]
    exact ukeep.trans (vr.mono (by simp))
  · rw [← thead]
    exact hu.mem

omit [Kernel.Proofs.NetworkConfig] in
theorem lowKept {p : Addr} (k : Registry.PC.Journal.kept p) : LowKeep p := by
  unfold LowKeep
  rcases k with role | file
  · have := Registry.role_below role; omega
  · have := Registry.file_bounds file; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem lowPark {p : Addr} (k : SysTransition.ParkKeep p) : LowKeep p := by
  have := k.bounds
  unfold LowKeep
  omega

abbrev AqTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (h : Nat) : Check :=
  HighCert.TickD LowKeep DmaRun.InputByte (AqLog h) w e sig

theorem AqTick.secure {k : Nat} {a c : PlatformState} {o : StepObs} (s : AqTick w e sig h k a c o) :
    HighCert.KernelSecure DmaRun.InputByte (AqLog h) w e sig k a c o :=
  ⟨s.1.1.1,s.1.1.2.1.1.1⟩

theorem AqTick.answer (hw : valid w) {k : Nat} {a c : PlatformState} {o : StepObs}
    (s : AqTick w e sig h k a c o) : Kernel.Proofs.Direct.SlotModel.NetRow.RxAnswerTick sig k a c o := by
  have tr := s.1.1.1
  have fr : Frame Registry.PC.Journal.kept a.cpu.external c.cpu.external :=
    Selected.traceFrame tr (fun p v mem hp => s.1.1.2.1.2 p v mem (lowKept hp))
      (fun _ hp => Direct.Inputs.stable hw (Registry.PC.Journal.kept_input hp))
  exact ⟨⟨.inl (fr.mono fun _ hp => .inl hp),s.1.1.2.2.1,fr.mono fun _ hp => .inr hp⟩,
    tr.descriptors,s.1.1.2.2.2,fun _ => tr.prior⟩

theorem aqPlanX {k r : Nat} {b u : PlatformState} {live : List Ena.RxCompletion} {flag : BitVec 8}
    (handler : KernelHandler w e sig) (ready : HighCert.Ready w e u)
    (state : KernelState u)
    (active : RunService.Active e sig b r live k u ∧ u.nic.dev.ctrl.adminTail = none)
    (pc : (view u).pc = 0x209db9) (hh : h < 13)
    (offset : (view u).regs[0] = bump (h*64)) (tag : (view u).regs[13] = bump h)
    (si : (view u).regs[6] = 0x1601000) (di : (view u).regs[7] = 0x123fe90)
    (byte2 : memLoad (view u).ram (0x123fe90+2) 8 = op)
    (byte3 : memLoad (view u).ram (0x123fe90+3) 8 = flag) :
    Resume.PlanCost e sig (AqTick w e sig h) 85 k u
      (fun j c => RunService.Active e sig b r live j c ∧
        HighCert.KernelResult DmaRun.InputByte w e u (AqPosted h op flag (view u)) c) :=
  ((aqWriteT (w := w) pc hh offset tag si di byte2 byte3).follow (protectsAq ready.world h)
    handler ready state (.refl _) (.refl _)
    (RunService.Active.slot_policy_ofIdle (aqRx h)
      (fun _ _ hp => RunService.input_config (AqByte.input hp)) fun _ hit => .inl hit.2) active (fun q => aqPause q)).weaken
    fun out => ⟨out.1.1,out.2⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low
