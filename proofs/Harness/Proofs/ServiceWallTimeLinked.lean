import Harness.Proofs.ServiceWallTimeCall
import Harness.Proofs.ServiceWallTimeCalculation
import Harness.Proofs.ServiceWallTimeStack

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Spec.Headline (mbedCode)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {ρ : KernelRun} {k n cut top : Nat} {s : Slot.CPU}

private theorem wallOutput {d e : Slot.CPU} {v : Word}
    (args : WallTimeCall s top) (write : Wall.Output d e (gpr s 7) v) :
    SameTransport d e ∧ Delta d e top ∧ SameFlags d e := by
  by_cases null : gpr s 7 = 0
  · have eq := write.absent null
    exact ⟨fun x _ => by rw [eq],.same eq,flags_same eq⟩
  obtain ⟨area,upper⟩ := args.dest null
  unfold Library.PrivateRange at area
  have lower : 0x100060130 ≤ (gpr s 7).toNat := by omega
  have ch := write.change
  refine ⟨.above ch (Nat.le_trans (by decide) lower),
    ⟨ch.expand (Nat.le_trans (by decide) lower) upper,?_⟩,?_⟩
  · intro x prot
    unfold Secure.Protected at prot
    exact ch.other x (by omega)
  · intro x flag
    have bounds : x.toNat < 0x100060130 ∨ x.toNat = 0x100160678 := by
      rcases flag with rfl|rfl|rfl <;> decide
    exact ch.other x (by omega)

open WallTime in
theorem WallTime.run (dvr : Driver ρ k cut) (h : dvr.link n s)
    (args : WallTimeCall s top) (allowed : dvr.permitted (stackTop s))
    (null : dvr.protect → gpr s 7 = 0) :
    dvr.stop ∨ ∃ m u value, n < m ∧ dvr.link m u ∧
      dvr.span n m ∧ Wall.Result (physicalEnv ρ k cut) s u value ∧
      SameTransport s u ∧ Delta s u top ∧ SameFlags s u ∧
      (mbedCode (stackTop s) → mbedCode u.RIP) := by
  have p := args.point
  have out := args.out
  have target : (stackTop s).toNat < memoryLimit Slot.Mem ∧ SafeReturn (stackTop s) := by
    rcases args.caller with lib | direct
    · obtain ⟨limit,safe,_⟩ := libraryReturn lib
      exact ⟨limit,safe⟩
    · rw [direct]; decide
  obtain ⟨a,pa,wa,da,fa,sa,la,bp,ka,za,ta⟩ := WallTime.enter p
  obtain ⟨b,pb,wb,mb,sb,ptr,buf,reg,kb,first,second⟩ := prepare pa
    (by rw [bp,← sa,BitVec.add_sub_cancel])
  have before := wa.join wb
  rcases dvr.walk h before.walk (fun _ => before) (by rw [p.rip]; decide)
      (by rw [pb.rip]; exact dvr.low 0xfa3 (by decide)) with done | ⟨i,le,hb,q₁⟩
  · exact .inl done
  rcases WallTime.call dvr hb pb ptr first second with done |
      ⟨j,c,value,lt,hc,q₂,pc,sc,kc,ch,sample,x,y,go,resp⟩
  · exact .inl done
  have back : stackPtr b + 8 + 8 = stackPtr a := by
    rw [sb,BitVec.add_assoc]; exact BitVec.sub_add_cancel _ _
  have high := pa.high
  have dist : (stackPtr b).toNat + 16 = (stackPtr a).toNat := by
    rw [sb,BitVec.toNat_sub_of_le (by change 16 ≤ (stackPtr a).toNat; omega)]
    change (stackPtr a).toNat-16+16 = _; omega
  have lo : globalEnd ≤ (stackPtr b).toNat-16 := by have := pb.high; omega
  have xr : gpr c 14 = stackPtr b := (kc 14 (by decide)).trans buf
  have arg : gpr c 3 = gpr s 7 := (kc 3 (by decide)).trans (reg.trans (ka 7 (by decide)))
  have r₁ : DataReadable b (stackPtr b) 8 := by
    rw [sb,show stackPtr a-16 = stackPtr a-8-8 by rw [BitVec.sub_sub]; rfl]
    exact pa.bank.free.2.2.2.2.2.1.of_external_eq mb
  have r₂ : DataReadable b (stackPtr b+8) 8 := by
    rw [sb,show stackPtr a-16 = stackPtr a-8-8 by rw [BitVec.sub_sub]; rfl,BitVec.sub_add_cancel]
    exact pa.bank.free.2.2.1.of_external_eq mb
  obtain ⟨d,pd,kd,ans⟩ := calculate (value := value) pc
    (by rw [xr]; exact ch.read r₁) (by rw [xr]; exact ch.read r₂) (by rw [xr]; exact sample)
  have pre := ((da.join (.same mb)).join (Delta.stack ch lo (by omega))).join (.same pd.mem)
  have flags := ((fa.then (flags_same mb)).then (flags_stack ch lo)).then (flags_same pd.mem)
  rw [arg] at pd
  obtain ⟨e,pe,we,protect,ge,write⟩ := save pd.toAt ((kd 3 (by decide)).trans arg)
    (fun ne => ⟨pre.change.write (out ne).1,(out ne).2.1⟩)
  rw [ans] at write
  obtain ⟨f,pf,gf⟩ := (ProtectedPath.start pe).edit (op := opff7 p.wide) 0xffb 4 (gpr e 4 + 16)
    (pinnedff7 p.wide) pe.ip rfl rfl
  have sp : stackPtr f = stackPtr a := by
    change gpr f 4 = _
    rw [gf,ge]
    change gpr d 4 + 16 = _
    rw [kd 4 (by decide)]
    change stackPtr c + 16 = _
    rw [sc,← back,BitVec.add_assoc]; rfl
  have mem : Binary.Change a d ((stackPtr b).toNat-16) (stackPtr a).toNat :=
    ((Binary.Change.still mb).then (ch.expand (Nat.le_refl _) (by omega))).then (.still pd.mem)
  have final : Launch.Machine.Frame f 0xffb 0 (wallBank s (stackTop s)) := by
    refine ⟨pf.mapped,p.wide,pf.ready,pf.ip,?_,?_⟩
    · rw [sp]; exact pa.bank.free.low
    rw [sp]
    have upper := pa.bank.used.move mem (Nat.le_refl _)
    have written : Upper e (stackPtr a) (wallBank s (stackTop s)) := by
      by_cases eq : gpr s 7 = 0
      · exact upper.move (.still (lo := 0) (write.absent eq)) (Nat.zero_le _)
      rcases (out eq).2.2 with below|above
      · exact upper.move write.change (by omega)
      · exact Mover.upperBelow write.change upper (by change (stackPtr a).toNat + 32 ≤ _; omega)
    exact written.move (.still (lo := 0) pf.mem) (Nat.zero_le _)
  obtain ⟨t,wt,rt,ip,st,mt,val,bx,g14,bp',kt⟩ := WallTime.leave final target.1 target.2 (WallTime.caller args.caller)
  have same := mt.trans pf.mem
  have tail := pf.safe.join wt
  have after := pd.walk.join (we.join tail.walk)
  have safe (needed : dvr.protect) := pd.safe.join ((protect (null needed)).join tail)
  rcases dvr.walk hc after safe (by rw [pc.ip]; decide) (by rw [ip]; exact allowed) with done | ⟨m,last,ht,q₃⟩
  · exact .inl done
  have td := ta.trans (SameTransport.above mem (Nat.le_trans (by decide) lo))
  obtain ⟨te,de,fe⟩ := wallOutput args write
  have tt : SameTransport e t := fun x _ => by rw [same]
  refine .inr ⟨m,t,value,by omega,ht,dvr.join (dvr.join q₁ q₂) q₃,?_,(td.trans te).trans tt,
    ((pre.widen args.upper).join de).join (.same same),
    (flags.then fe).then (flags_same same),fun hlib => by rw [ip]; exact hlib⟩
  refine ⟨⟨x,y,(go.prepend before.walk.forget).append after.forget,resp⟩,
    rt,ip,by rw [st,sp,sa],?_,?_,?_,d,pre,flags,write.change.then (.still same),
    fun eq => same.trans (write.absent eq),fun ne => by rw [same,write.present ne]⟩
  · intro j hj
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
    · exact bx
    · exact bp'
    · rw [kt 12 (by decide),gf,ge]; exact (kd 12 (by decide)).trans
        ((kc 12 (by decide)).trans ((kb 12 (by decide)).trans (ka 12 (by decide))))
    · rw [kt 13 (by decide),gf,ge]; exact (kd 13 (by decide)).trans
        ((kc 13 (by decide)).trans ((kb 13 (by decide)).trans (ka 13 (by decide))))
    · exact g14
    · rw [kt 15 (by decide),gf,ge]; exact (kd 15 (by decide)).trans
        ((kc 15 (by decide)).trans ((kb 15 (by decide)).trans (ka 15 (by decide))))
  · rw [val,gf,ge]; exact ans
  · intro eq zero
    rw [same,write.absent eq,pd.mem]
    exact arenaStack ch lo (by rw [mb]; exact za zero)

theorem wallTimeBody : WallTimeBody := by
  intro ρ k n cut top cfg z s h horizon view dispatch sim args
  exact WallTime.run (n := n) (WallTime.wireDriver horizon view dispatch sim cfg z)
    h args True.intro (fun hfalse => False.elim hfalse)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
