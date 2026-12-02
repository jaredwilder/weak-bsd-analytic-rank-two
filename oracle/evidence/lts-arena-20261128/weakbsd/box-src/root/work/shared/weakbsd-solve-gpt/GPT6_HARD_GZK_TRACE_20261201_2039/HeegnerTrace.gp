\\p 80
E=ellinit([0,0,0,-6786025,0]);
print("TRACE_TEST_BEGIN ",getwalltime());
print("CONDUCTOR=",ellglobalred(E)[1]);
print("HEEGNER_POINT=",ellheegner(E));
print("TRACE_TEST_FINISH ",getwalltime());
