import Kernel.Proofs.FamilyVectorIOStrongRound

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {i : Fin 16} {t ret acc : Addr} {k j : Nat} {x : View} {c f : PlatformState}

abbrev NextS (w : InitialWorld) (i : Fin 16) (t ret : Addr) (x : View) (k : Nat) (g : View) : Prop :=
  ∃ acc', Round w i t ret x (k+1) acc' g ∧ Direct.FsRun.SameChannels x.ram g.ram

structure AtExitS (w : InitialWorld) (t ret : Addr) (x g : View) : Prop where
  exit : AtExit t ret x g
  tables : Direct.FsRun.RuntimeTables w g.ram
  pool : Direct.HighCopy.PoolBacked g.ram
  chan : Direct.FsRun.SameChannels x.ram g.ram

theorem postPlanS (he : EnvValid c6iMetalLayout e) (env : Env i t x) (small : x.regs[1].toNat ≤ 16)
    (ready : HighCert.Ready w e f) (seg : Trap.Segments f) {y : View}
    (r : Round w i t ret x k acc y) (bk : Back w i t x y (view f))
    (kc : Direct.SysTransition.kernelCode f.cpu.CS) (chan : Direct.FsRun.SameChannels x.ram (view f).ram) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (SegCheck w e sig C (UserCopy.Bulk.slotStores true i) j f) n j f
      (fun _ g => (Trail w e f g ∧
        (NextS w i t ret x k (view g) ∨ AtExitS w t ret x (view g))) ∧
        Direct.SysTransition.kernelCode g.cpu.CS) := by
  have lo := env.lo
  have hi := env.hi
  have lt := r.lt
  have safe := UserCopy.Bulk.slotStores.protects ready.world true i
  have b64 : (t+64).toNat = t.toNat+64 := addr_sum _ 64 (by omega)
  have bq : (t+64 + bump (16*k)).toNat = t.toNat+64+16*k := by
    rw [show bump (16*k) = BitVec.ofNat 64 (16*k) from rfl,addr_sum _ _ (by omega),b64]
  have bq8 : (t+64 + bump (16*k) + 8).toNat = t.toNat+72+16*k := by
    show (t+64 + bump (16*k) + BitVec.ofNat 64 8).toNat = _
    rw [addr_sum _ 8 (by omega),bq]
    omega
  have r14 : (view f).regs[14] = t+64 + bump (16*k) + 8 := bk.r14.trans r.head.r14
  have qin : Inside (Kept56 t) (t+64 + bump (16*k) + 8) (64/8) :=
    ⟨by omega,by omega,fun p l u => env.kept56 (by omega) (by omega)⟩
  have len : memLoad (view f).ram (view f).regs[14] 64 =
      memLoad y.ram (t+64 + bump (16*k) + 8) 64 := by
    rw [r14]
    exact bk.above.load qin
  have rd : Inside Inputs (view f).regs[14] 8 := by
    rw [r14]
    exact ⟨by omega,by omega,fun p l u => stackInput (by omega) (by omega)⟩
  have finish {v : Addr} {Q : View → Prop} (sub : ∀ z, Q z → Out v (view f) z)
      {g : PlatformState} (res : HighCert.TrapResult NoDev w e f Q g) :
      Trail w e f g ∧ (NextS w i t ret x k (view g) ∨ AtExitS w t ret x (view g)) := by
    obtain ⟨tr,z,q,pcz,regs,mem⟩ := TrapResult.split res
    have out := sub z q
    rw [out.ram] at mem
    have keep : Direct.HighCert.Backing (view f).ram (view g).ram := tr.2.2.2.2.2.1
    have fr : Frame (Kept56 t) y.ram (view g).ram :=
      bk.above.trans (mem.mono fun q hq => stackInput (by have := hq.1.1; omega) hq.1.2)
    refine ⟨tr,.inr ⟨⟨pcz.trans out.pc,?_,env.savesIn fr r.words,
      bk.unt.trans (mem.mono fun _ hp => hp.1)⟩,
      bk.tables.frame (mem.mono fun _ hp => Direct.FsRun.Records.input hp),bk.pool.keep keep,
      chan.trans (Direct.FsRun.TableBytes.channels (mem.mono fun _ hp =>
        Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp)))⟩⟩
    rw [regs]
    exact out.sp.trans bk.sp
  by_cases hv : (view f).regs[0] = 0x4000000000000000
  · exact ⟨_,by decide,(stackPlanK (C := C) (j := j) he ready seg safe kc (blockedK bk.pc hv)).weaken
      fun hh => ⟨finish (fun _ q => q) hh.1,hh.2⟩⟩
  by_cases neg : (view f).regs[0].msb = true
  · exact ⟨_,by decide,(stackPlanK (C := C) (j := j) he ready seg safe kc
      (failedK bk.pc hv neg)).weaken fun hh => ⟨finish (fun _ q => q) hh.1,hh.2⟩⟩
  have pos : (view f).regs[0].msb = false := by simpa using neg
  by_cases short : (view f).regs[0].toNat < (memLoad y.ram (t+64 + bump (16*k) + 8) 64).toNat
  · exact ⟨_,by decide,(stackPlanK (C := C) (j := j) he ready seg safe kc
      (shortK bk.pc hv pos len rd short)).weaken fun hh => ⟨finish (fun _ q => q) hh.1,hh.2⟩⟩
  have ge : (memLoad y.ram (t+64 + bump (16*k) + 8) 64).toNat ≤ (view f).regs[0].toNat := by
    omega
  by_cases rest : (view f).regs[3] - 1 = 0
  · exact ⟨_,by decide,(stackPlanK (C := C) (j := j) he ready seg safe kc
      (lastK bk.pc hv pos len rd ge rest)).weaken fun hh => ⟨finish (fun _ q => q) hh.1,hh.2⟩⟩
  refine ⟨_,by decide,(stackPlanK (C := C) (j := j) he ready seg safe kc
    (moreK bk.pc hv pos len rd ge rest)).weaken fun {_ g} hh => ?_⟩
  obtain ⟨res,code⟩ := hh
  obtain ⟨tr,z,nx,pcz,regs,mem⟩ := TrapResult.split res
  rw [nx.ram] at mem
  have keep : Direct.HighCert.Backing (view f).ram (view g).ram := tr.2.2.2.2.2.1
  have rg (j : Nat) (hj : j < 32) : (view g).regs[j] = z.regs[j] := by rw [regs]
  have fr : Frame (Kept56 t) y.ram (view g).ram :=
    bk.above.trans (mem.mono fun q hq => stackInput (by have := hq.1.1; omega) hq.1.2)
  have b320 : (t+320).toNat = t.toNat+320 := addr_sum _ 320 (by omega)
  have fdin : Inside (Kept56 t) (t+320) (64/8) :=
    ⟨by omega,by omega,fun p l u => env.kept56 (by omega) (by omega)⟩
  have rest' : x.regs[1] - bump k - 1 ≠ 0 := by
    rw [bk.bx,r.bx] at rest
    exact rest
  have chanG : Direct.FsRun.SameChannels x.ram (view g).ram :=
    chan.trans (Direct.FsRun.TableBytes.channels (mem.mono fun _ hp =>
      Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp)))
  refine ⟨⟨tr,.inl ⟨(view g).regs[13],⟨⟨pcz.trans nx.pc,?_,?_,?_⟩,?_,?_,rfl,?_,
    moreLeft _ _ lt rest',env.savesIn fr r.words,bk.unt.trans (mem.mono fun _ hp => hp.1),
    by rw [fr.load fdin]; exact r.fd,
    residentMove bk.ctx mem (fun _ => layoutIn) (fun _ => pagesIn) keep,
    bk.tables.frame (mem.mono fun _ hp => Direct.FsRun.Records.input hp),bk.pool.keep keep⟩,
    chanG⟩⟩,code⟩
  · rw [rg 4 (by decide),nx.keep 4 (by decide) (by decide)]
    exact bk.sp
  · rw [rg 5 (by decide),nx.keep 5 (by decide) (by decide),bk.bp]
    exact r.head.bp
  · rw [rg 14 (by decide),nx.r14,r14,nextEntry]
  · rw [rg 3 (by decide),nx.bx,bk.bx,r.bx,nextCount]
  · rw [rg 12 (by decide),nx.keep 12 (by decide) (by decide),bk.r12]
    exact r.r12
  · rw [rg 15 (by decide),nx.keep 15 (by decide) (by decide),bk.r15]
    exact r.r15

theorem roundPlanS (he : EnvValid c6iMetalLayout e) (env : Env i t x) (small : x.regs[1].toNat ≤ 16)
    (Ci : C → i ≠ 0) (ready : HighCert.Ready w e c) (seg : Trap.Segments c)
    (r : Round w i t ret x k acc (view c)) (kc : Direct.SysTransition.kernelCode c.cpu.CS)
    (chan : Direct.FsRun.SameChannels x.ram (view c).ram) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (SegCheck w e sig C (UserCopy.Bulk.slotStores true i) j c) n j c
      (fun _ g => (Trail w e c g ∧ (NextS w i t ret x k (view g) ∨ AtExitS w t ret x (view g))) ∧
        Direct.SysTransition.kernelCode g.cpu.CS) := by
  obtain ⟨m,plan⟩ := bindSegments
    (S := fun _ g => (Trail w e c g ∧ (NextS w i t ret x k (view g) ∨ AtExitS w t ret x (view g))) ∧
      Direct.SysTransition.kernelCode g.cpu.CS)
    (callPlanS (C := C) (sig := sig) (j := j) he env small ready seg r kc chan) fun {j' d} h => by
      obtain ⟨⟨tr,inn,chD⟩,kd⟩ := h
      obtain ⟨n1,_,p1⟩ := innerPlanS (C := C) (sig := sig) (j := j') he env Ci tr.1 tr.2.1 inn kd chD
      obtain ⟨m1,p2⟩ := bindSegments
        (S := fun _ g => (Trail w e c g ∧ (NextS w i t ret x k (view g) ∨ AtExitS w t ret x (view g))) ∧
          Direct.SysTransition.kernelCode g.cpu.CS)
        p1 fun {j'' f} h2 => by
          obtain ⟨⟨tr2,bk,chF⟩,kf⟩ := h2
          obtain ⟨n2,_,p3⟩ := postPlanS (C := C) (sig := sig) (j := j'') he env small tr2.1 tr2.2.1 r bk
            kf chF
          refine ⟨n2,p3.weaken fun h3 => ?_⟩
          exact ⟨⟨TrapResult.then (TrapResult.then tr tr2) h3.1.1,h3.1.2⟩,h3.2⟩
      exact ⟨n1+m1,p2⟩
  exact ⟨5+m,by omega,plan⟩

theorem loopPlanS (he : EnvValid c6iMetalLayout e) (env : Env i t x) (small : x.regs[1].toNat ≤ 16)
    (Ci : C → i ≠ 0) : ∀ (m k : Nat) (acc : Addr) (c : PlatformState) (j : Nat),
      x.regs[1].toNat - k = m → HighCert.Ready w e c → Trap.Segments c →
      Round w i t ret x k acc (view c) → Direct.SysTransition.kernelCode c.cpu.CS →
      Direct.FsRun.SameChannels x.ram (view c).ram →
      ∃ n, 0 < n ∧ Resume.PlanCost e sig (SegCheck w e sig C (UserCopy.Bulk.slotStores true i) j c) n j c
        (fun _ g => (Trail w e c g ∧ AtExitS w t ret x (view g)) ∧
          Direct.SysTransition.kernelCode g.cpu.CS) := by
  intro m
  induction m with
  | zero =>
    intro k acc c j hm _ _ r _ _
    have := r.lt
    omega
  | succ m ih =>
    intro k acc c j hm ready seg r kc chan
    obtain ⟨n,pos,p⟩ := roundPlanS (C := C) (sig := sig) (j := j) he env small Ci ready seg r kc chan
    obtain ⟨m',p'⟩ := bindSegments
      (S := fun _ g => (Trail w e c g ∧ AtExitS w t ret x (view g)) ∧
        Direct.SysTransition.kernelCode g.cpu.CS) p fun {j' g} h => by
        obtain ⟨⟨tr,out⟩,kg⟩ := h
        rcases out with ⟨acc',r',ch'⟩ | ex
        · obtain ⟨n',_,p''⟩ := ih (k+1) acc' g j' (by omega) tr.1 tr.2.1 r' kg ch'
          refine ⟨n',p''.weaken fun h' => ?_⟩
          exact ⟨⟨TrapResult.then tr h'.1.1,h'.1.2⟩,h'.2⟩
        · exact ⟨0,.here ⟨⟨tr,ex⟩,kg⟩⟩
    exact ⟨n+m',by omega,p'⟩

end Kernel.Proofs.Direct.SlotModel.VectorIO
