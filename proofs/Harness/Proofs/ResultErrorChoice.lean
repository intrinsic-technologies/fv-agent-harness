import Harness.Proofs.ResultErrorTests
import Harness.Proofs.ResultErrorLeaves

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Err
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open _root_.JobChannel.Harness (literal)
open Harness.Spec.Headline

variable {s t origin : CPU}

private theorem other (v : Int) (miss :
    v ≠ -1 ∧ v ≠ -2 ∧ v ≠ -5 ∧ v ≠ -8 ∧ v ≠ -9 ∧
    v ≠ -10 ∧ v ≠ -11 ∧ v ≠ -12 ∧ v ≠ -13 ∧ v ≠ -14 ∧
    v ≠ -17 ∧ v ≠ -20 ∧ v ≠ -21 ∧ v ≠ -22 ∧ v ≠ -24 ∧
    v ≠ -28 ∧ v ≠ -32 ∧ v ≠ -38 ∧ v ≠ -39) :
    ResultIO.errno v = "E?" := by
  unfold ResultIO.errno
  split <;> first | rfl | omega

theorem selectName (site : Binary.Site nameCode s 0x15b4) (v : Int)
    (value : (gpr s 7).toInt = v) : Selected s (ResultIO.errno v) := by
  have p0 := site.tracked
  have r0 : gpr s = gpr s := rfl
  obtain ⟨s15b4,p15b4,e15b4⟩ := test15b4 p0
  have r15b4 := e15b4.trans r0
  rw [value] at p15b4
  by_cases c15b4 : v ≤ -15
  · rw [ite_eq_left c15b4] at p15b4
    obtain ⟨s15f1,p15f1,e15f1⟩ := test15f1 p15b4
    have r15f1 := e15f1.trans r15b4
    rw [r15b4,value] at p15f1
    by_cases c15f1 : v ≤ -25
    · rw [ite_eq_left c15f1] at p15f1
      obtain ⟨s1659,p1659,e1659⟩ := test1659 p15f1
      have r1659 := e1659.trans r15f1
      rw [r15f1,value] at p1659
      by_cases c1659 : v ≤ -33
      · rw [ite_eq_left c1659] at p1659
        obtain ⟨s165f,p165f,e165f⟩ := test165f p1659
        have r165f := e165f.trans r1659
        rw [r1659,value] at p165f
        by_cases c165f : v = -39
        · rw [ite_eq_left c165f] at p165f
          rw [show v = -39 from by omega]
          exact load16d8 p165f r165f
        · rw [ite_eq_right c165f] at p165f
          obtain ⟨s1665,p1665,e1665⟩ := test1665 p165f
          have r1665 := e1665.trans r165f
          rw [r165f,value] at p1665
          by_cases c1665 : v = -38
          · rw [ite_eq_left c1665] at p1665
            rw [show v = -38 from by omega]
            exact load166f p1665 r1665
          · rw [ite_eq_right c1665] at p1665
            rw [other v (by repeat' first | constructor | omega)]
            exact load173b p1665 r1665
      · rw [ite_eq_right c1659] at p1659
        obtain ⟨s1678,p1678,e1678⟩ := test1678 p1659
        have r1678 := e1678.trans r1659
        rw [r1659,value] at p1678
        by_cases c1678 : v = -32
        · rw [ite_eq_left c1678] at p1678
          rw [show v = -32 from by omega]
          exact load16e1 p1678 r1678
        · rw [ite_eq_right c1678] at p1678
          obtain ⟨s167e,p167e,e167e⟩ := test167e p1678
          have r167e := e167e.trans r1678
          rw [r1678,value] at p167e
          by_cases c167e : v = -28
          · rw [ite_eq_left c167e] at p167e
            rw [show v = -28 from by omega]
            exact load1688 p167e r167e
          · rw [ite_eq_right c167e] at p167e
            rw [other v (by repeat' first | constructor | omega)]
            exact load173b p167e r167e
    · rw [ite_eq_right c15f1] at p15f1
      obtain ⟨s15f7,p15f7,e15f7⟩ := test15f7 p15f1
      have r15f7 := e15f7.trans r15f1
      rw [r15f1,value] at p15f7
      by_cases c15f7 : v ≤ -22
      · rw [ite_eq_left c15f7] at p15f7
        obtain ⟨s1691,p1691,e1691⟩ := test1691 p15f7
        have r1691 := e1691.trans r15f7
        rw [r15f7,value] at p1691
        by_cases c1691 : v = -24
        · rw [ite_eq_left c1691] at p1691
          rw [show v = -24 from by omega]
          exact load170e p1691 r1691
        · rw [ite_eq_right c1691] at p1691
          obtain ⟨s1697,p1697,e1697⟩ := test1697 p1691
          have r1697 := e1697.trans r1691
          rw [r1691,value] at p1697
          by_cases c1697 : v = -22
          · rw [ite_eq_left c1697] at p1697
            rw [show v = -22 from by omega]
            exact load16a1 p1697 r1697
          · rw [ite_eq_right c1697] at p1697
            rw [other v (by repeat' first | constructor | omega)]
            exact load173b p1697 r1697
      · rw [ite_eq_right c15f7] at p15f7
        obtain ⟨s1601,p1601,e1601⟩ := test1601 p15f7
        have r1601 := e1601.trans r15f7
        rw [r15f7,value] at p1601
        by_cases c1601 : v = -21
        · rw [ite_eq_left c1601] at p1601
          rw [show v = -21 from by omega]
          exact load16f3 p1601 r1601
        · rw [ite_eq_right c1601] at p1601
          obtain ⟨s160b,p160b,e160b⟩ := test160b p1601
          have r160b := e160b.trans r1601
          rw [r1601,value] at p160b
          by_cases c160b : v = -20
          · rw [ite_eq_left c160b] at p160b
            rw [show v = -20 from by omega]
            exact load16ea p160b r160b
          · rw [ite_eq_right c160b] at p160b
            obtain ⟨s1615,p1615,e1615⟩ := test1615 p160b
            have r1615 := e1615.trans r160b
            rw [r160b,value] at p1615
            by_cases c1615 : v = -17
            · rw [ite_eq_left c1615] at p1615
              rw [show v = -17 from by omega]
              exact load161f p1615 r1615
            · rw [ite_eq_right c1615] at p1615
              rw [other v (by repeat' first | constructor | omega)]
              exact load173b p1615 r1615
  · rw [ite_eq_right c15b4] at p15b4
    obtain ⟨s15ba,p15ba,e15ba⟩ := test15ba p15b4
    have r15ba := e15ba.trans r15b4
    rw [r15b4,value] at p15ba
    by_cases c15ba : v ≤ -10
    · rw [ite_eq_left c15ba] at p15ba
      obtain ⟨s15c0,p15c0,e15c0⟩ := test15c0 p15ba
      have r15c0 := e15c0.trans r15ba
      rw [r15ba,value] at p15c0
      by_cases c15c0 : v ≤ -13
      · rw [ite_eq_left c15c0] at p15c0
        obtain ⟨s16aa,p16aa,e16aa⟩ := test16aa p15c0
        have r16aa := e16aa.trans r15c0
        rw [r15c0,value] at p16aa
        by_cases c16aa : v = -14
        · rw [ite_eq_left c16aa] at p16aa
          rw [show v = -14 from by omega]
          exact load1729 p16aa r16aa
        · rw [ite_eq_right c16aa] at p16aa
          obtain ⟨s16b0,p16b0,e16b0⟩ := test16b0 p16aa
          have r16b0 := e16b0.trans r16aa
          rw [r16aa,value] at p16b0
          by_cases c16b0 : v = -13
          · rw [ite_eq_left c16b0] at p16b0
            rw [show v = -13 from by omega]
            exact load16ba p16b0 r16b0
          · rw [ite_eq_right c16b0] at p16b0
            rw [other v (by repeat' first | constructor | omega)]
            exact load173b p16b0 r16b0
      · rw [ite_eq_right c15c0] at p15c0
        obtain ⟨s15ca,p15ca,e15ca⟩ := test15ca p15c0
        have r15ca := e15ca.trans r15c0
        rw [r15c0,value] at p15ca
        by_cases c15ca : v = -12
        · rw [ite_eq_left c15ca] at p15ca
          rw [show v = -12 from by omega]
          exact load1717 p15ca r15ca
        · rw [ite_eq_right c15ca] at p15ca
          obtain ⟨s15d4,p15d4,e15d4⟩ := test15d4 p15ca
          have r15d4 := e15d4.trans r15ca
          rw [r15ca,value] at p15d4
          by_cases c15d4 : v = -11
          · rw [ite_eq_left c15d4] at p15d4
            rw [show v = -11 from by omega]
            exact load16fc p15d4 r15d4
          · rw [ite_eq_right c15d4] at p15d4
            obtain ⟨s15de,p15de,e15de⟩ := test15de p15d4
            have r15de := e15de.trans r15d4
            rw [r15d4,value] at p15de
            by_cases c15de : v = -10
            · rw [ite_eq_left c15de] at p15de
              rw [show v = -10 from by omega]
              exact load15e8 p15de r15de
            · rw [ite_eq_right c15de] at p15de
              rw [other v (by repeat' first | constructor | omega)]
              exact load173b p15de r15de
    · rw [ite_eq_right c15ba] at p15ba
      obtain ⟨s1628,p1628,e1628⟩ := test1628 p15ba
      have r1628 := e1628.trans r15ba
      rw [r15ba,value] at p1628
      by_cases c1628 : v ≤ -6
      · rw [ite_eq_left c1628] at p1628
        obtain ⟨s16c3,p16c3,e16c3⟩ := test16c3 p1628
        have r16c3 := e16c3.trans r1628
        rw [r1628,value] at p16c3
        by_cases c16c3 : v = -9
        · rw [ite_eq_left c16c3] at p16c3
          rw [show v = -9 from by omega]
          exact load1732 p16c3 r16c3
        · rw [ite_eq_right c16c3] at p16c3
          obtain ⟨s16c9,p16c9,e16c9⟩ := test16c9 p16c3
          have r16c9 := e16c9.trans r16c3
          rw [r16c3,value] at p16c9
          by_cases c16c9 : v = -8
          · rw [ite_eq_left c16c9] at p16c9
            rw [show v = -8 from by omega]
            exact load16cf p16c9 r16c9
          · rw [ite_eq_right c16c9] at p16c9
            rw [other v (by repeat' first | constructor | omega)]
            exact load173b p16c9 r16c9
      · rw [ite_eq_right c1628] at p1628
        obtain ⟨s1632,p1632,e1632⟩ := test1632 p1628
        have r1632 := e1632.trans r1628
        rw [r1628,value] at p1632
        by_cases c1632 : v = -5
        · rw [ite_eq_left c1632] at p1632
          rw [show v = -5 from by omega]
          exact load1720 p1632 r1632
        · rw [ite_eq_right c1632] at p1632
          obtain ⟨s163c,p163c,e163c⟩ := test163c p1632
          have r163c := e163c.trans r1632
          rw [r1632,value] at p163c
          by_cases c163c : v = -1
          · rw [ite_eq_left c163c] at p163c
            rw [show v = -1 from by omega]
            exact load1705 p163c r163c
          · rw [ite_eq_right c163c] at p163c
            obtain ⟨s1646,p1646,e1646⟩ := test1646 p163c
            have r1646 := e1646.trans r163c
            rw [r163c,value] at p1646
            by_cases c1646 : v = -2
            · rw [ite_eq_left c1646] at p1646
              rw [show v = -2 from by omega]
              exact load1650 p1646 r1646
            · rw [ite_eq_right c1646] at p1646
              rw [other v (by repeat' first | constructor | omega)]
              exact load173b p1646 r1646
end JobChannel.HTTPS.Agent.ProcessResults.Err
