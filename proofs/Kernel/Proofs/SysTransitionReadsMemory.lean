import Kernel.Proofs.SysTransitionSecureGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunSecurity (BusAgree replaceRam)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b c : PlatformState} {o : StepObs} {D : Addr → Prop}
  {J : Addr → UInt8 → Prop} {x : View} {pc : Addr} {op : Form}

def PrivateLocal (op : Form) (x : View) : Prop :=
  ∀ m : Ram, Frame (fun p => ¬ Kernel.Spec.PageTable.privatePage.contains p) x.ram m →
    op.guard x → op.guard {x with ram := m} ∧
      ∀ sample, op.eval {x with ram := m} sample = op.eval x sample

omit [Kernel.Proofs.NetworkConfig] in
theorem low_private {p : Addr} (lo : p.toNat < 2^30) :
    ¬ Kernel.Spec.PageTable.privatePage.contains p := by
  intro hit
  have := (UserState.slot_high (UserRun.private_slot hit)).1
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem realizes_agree {P : Addr → Prop} {s t u : BusCpu} {other : Uart.Bus} {eff : Effect}
    (h : Realizes s t eff) (j : Realizes {s with external := other} u eff)
    (r : residue t = residue u) (hw : HighCert.Allowed s.external.ram eff.write)
    (same : AgreeOutside P other.ram s.external.ram)
    (out : s.external.writesRev = other.writesRev) : BusAgree P t u := by
  have wr := hw.log s.external
  have wr' := hw.log other
  have mem : Frame (fun p => ¬ P p) s.external.ram other.ram := same
  refine ⟨h.full j r,?_,?_⟩
  · rw [h.bus,j.bus,wr.2,wr'.2,out]
  · rw [h.bus,j.bus,Write.projection,Write.projection]
    exact fun p hp => (Write.pair (z := eff.write) mem p hp).symm

theorem readsMemory (wit : HighCert.Witness D J w e sig k b c o x pc op)
    (site : HighCert.Site D pc op)
    (loc : ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 (raiseSignal (sig k) b).cpu.CR3 = some v →
      v ≠ 0 → PrivateLocal op (view b)) : ReadsAt e sig k b := by
  intro v act ne t step m same
  have ha := wit.ready.raise (sig k)
  letI : Bindings := bindAt e (raiseSignal (sig k) b)
  have cpu := ha.cpuInput wit.clear
  have rel := wit.same
  rw [← view_raise (sig k) b] at rel
  have loc' : PrivateLocal op (view (raiseSignal (sig k) b)) := by
    rw [view_raise]
    exact loc v act ne
  obtain ⟨g0,_⟩ := site.stable rel wit.guard
  have fr : Frame (fun p => ¬ Kernel.Spec.PageTable.privatePage.contains p)
      (raiseSignal (sig k) b).cpu.external m := fun p hp => same p hp
  obtain ⟨g1,e1⟩ := loc' m fr g0
  let s0 := input e (raiseSignal (sig k) b)
  let alt : Uart.Bus := ⟨m,e.uartStatus (raiseSignal (sig k) b).stepNum,[],[]⟩
  let s := {s0 with external := alt}
  have cpu' := HighCert.Input.alternate cpu alt (fr.mono fun _ hp => low_private hp.low)
  have pc0 : s0.RIP = pc := rel.pc.trans wit.ip
  have code0 : Encoded s0.RIP op.bytes := by
    rw [pc0]
    exact site.bytes
  obtain ⟨allowed,t1,step1,book1,raw1⟩ :=
    site.checked (raiseSignal (sig k) b).tsc rfl s0 cpu ha.vmx code0 g0
  obtain ⟨_,u,step',book',raw'⟩ :=
    site.checked (raiseSignal (sig k) b).tsc rfl s cpu' ha.vmx code0 g1
  have e1' : ∀ smp, op.eval (project s) smp = op.eval (project s0) smp := e1
  rw [e1'] at raw'
  have ht : t = t1 := by
    have h1 := step.symm.trans step1
    injection h1 with h2
    injection h2
  subst ht
  exact ⟨u,step',realizes_agree raw1 raw' (book1.trans book'.symm) allowed same rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem region_private {P : Addr → Prop} {m m' : Ram} {a p : Addr} {n : Nat}
    (h : Kernel.Proofs.Direct.HighCert.Region P m a p n)
    (off : ∀ i, i < n → ¬ Kernel.Spec.PageTable.privatePage.contains (p + bump i))
    (fr : Frame (fun q => ¬ Kernel.Spec.PageTable.privatePage.contains q) m m') :
    Kernel.Proofs.Direct.HighCert.Region P m' a p n :=
  ⟨h.mapping,fun i hi => (fr _ (off i hi)) ▸ h.present i hi⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem load_private {m m' : Ram} {p : Addr} {n : Nat}
    (off : ∀ i, i < n/8 → ¬ Kernel.Spec.PageTable.privatePage.contains (p + bump i))
    (fr : Frame (fun q => ¬ Kernel.Spec.PageTable.privatePage.contains q) m m') :
    memLoad m' p n = memLoad m p n :=
  memLoad_congr fun i hi => congrArg (fun b : Option UInt8 => b.getD 0) (fr _ (off i hi))

omit [Kernel.Proofs.NetworkConfig] in
theorem read8_private (p : Addr) (r : BitVec 3) (am : AddrMode) (x : View)
    (off : ∀ i, i < 1 → ¬ Kernel.Spec.PageTable.privatePage.contains (p + bump i)) :
    PrivateLocal (Kernel.Proofs.Direct.HighCert.Form.read8 p r am) x := by
  intro m fr g
  change Kernel.Proofs.Direct.HighCert.Read x.ram (x.ea am (3+am.tail.length)) p 1 at g
  have rd := load_private (n := 8) off fr
  refine ⟨region_private g off fr,fun _ => ?_⟩
  change Effect.mk _ (x.put (gprNumber 0 0 r) ((memLoad m p 8).setWidth 64)) x.flags .none = _
  rw [rd]; rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem load64_private (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode) (x : View)
    (off : ∀ i, i < 8 → ¬ Kernel.Spec.PageTable.privatePage.contains (p + bump i)) :
    PrivateLocal (Kernel.Proofs.Direct.HighCert.Form.load64 p rex r am) x := by
  intro m fr g
  change Kernel.Proofs.Direct.HighCert.Read x.ram (x.ea am (3+am.tail.length)) p 8 at g
  have rd := load_private (n := 64) off fr
  refine ⟨region_private g off fr,fun _ => ?_⟩
  change Effect.mk _ (x.put (Direct.Form.operandReg rex r) (memLoad m p 64)) x.flags .none = _
  rw [rd]; rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem store8X_private (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode) (x : View)
    (off : ∀ i, i < 1 → ¬ Kernel.Spec.PageTable.privatePage.contains (p + bump i)) :
    PrivateLocal (Kernel.Proofs.Direct.HighCert.Form.store8X p rex r am) x := by
  intro m fr g
  change Kernel.Proofs.Direct.HighCert.Store x.ram (x.ea am (3+am.tail.length)) p 1 at g
  exact ⟨region_private g off fr,fun _ => rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem store64_private (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode) (x : View)
    (off : ∀ i, i < 8 → ¬ Kernel.Spec.PageTable.privatePage.contains (p + bump i)) :
    PrivateLocal (Kernel.Proofs.Direct.HighCert.Form.store64 p rex r am) x := by
  intro m fr g
  change Kernel.Proofs.Direct.HighCert.Store x.ram (x.ea am (3+am.tail.length)) p 8 at g
  exact ⟨region_private g off fr,fun _ => rfl⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
